## One straight-line environment. A name maps to a few atoms.
## Unknown stays absent, so a typedef is quiet.
## At `#if` the environment splits. A fact is kept after `#endif` only when
## every side has it. A fact that is only on one side is a near miss.

import std/sets
import std/tables

type Atom* = enum
  atNull, atFreed, atClosed, atLocale, atUninit

type PpAtoms* = object
  before: Table[string, set[Atom]]
  sides: seq[Table[string, set[Atom]]]

type Flow* = object
  now*: Table[string, set[Atom]]
  stack*: seq[PpAtoms]

type PpNames* = object
  before: HashSet[string]
  sides: seq[HashSet[string]]

proc copyAtoms(src: Table[string, set[Atom]]): Table[string, set[Atom]] =
  result = initTable[string, set[Atom]]()
  for name, atoms in src:
    result[name] = atoms

proc copyNames(src: HashSet[string]): HashSet[string] =
  result = initHashSet[string]()
  for name in src:
    result.incl(name)

proc clearFlow*(flow: var Flow) =
  flow.now.clear()

proc hasAtom*(flow: Flow, name: string, atom: Atom): bool =
  name in flow.now and atom in flow.now[name]

proc putAtom*(flow: var Flow, name: string, atom: Atom) =
  if name notin flow.now:
    flow.now[name] = {}
  flow.now[name].incl(atom)

proc dropAtom*(flow: var Flow, name: string, atom: Atom) =
  if name in flow.now:
    flow.now[name].excl(atom)
    if flow.now[name].card == 0:
      flow.now.del(name)

proc dropName*(flow: var Flow, name: string) =
  if name in flow.now:
    flow.now.del(name)

proc branchAtoms*(flow: var Flow, word: string, near: var CountTable[string]) =
  ## Split or join on a conditional directive. Other directives are ignored.
  if word in ["if", "ifdef", "ifndef"]:
    flow.stack.add(PpAtoms(before: copyAtoms(flow.now), sides: @[]))
  elif word in ["else", "elif", "elifdef", "elifndef"]:
    if flow.stack.len == 0:
      return
    flow.stack[^1].sides.add(copyAtoms(flow.now))
    flow.now = copyAtoms(flow.stack[^1].before)
  elif word == "endif":
    if flow.stack.len == 0:
      return
    var top = flow.stack[^1]
    flow.stack.setLen(flow.stack.len - 1)
    top.sides.add(copyAtoms(flow.now))
    flow.now = copyAtoms(top.before)
    if top.sides.len == 0:
      return
    var names = initHashSet[string]()
    for side in top.sides:
      for name in side.keys:
        names.incl(name)
    for name in names:
      var common = {atNull, atFreed, atClosed, atLocale, atUninit}
      var saw = false
      for side in top.sides:
        saw = true
        let have = if name in side: side[name] else: {}
        common = common * have
      var unionAtoms: set[Atom] = {}
      for side in top.sides:
        if name in side:
          unionAtoms = unionAtoms + side[name]
      if saw and (unionAtoms - common).card > 0:
        near.inc("flow")
      if common.card > 0:
        var kept = common
        if name in top.before:
          kept.incl(top.before[name])
        flow.now[name] = kept

proc branchNames*(stack: var seq[PpNames], current: var HashSet[string], word: string) =
  ## Declarations on one side of `#if` are not a second declaration on the other.
  ## A name declared before the directive stays declared after it.
  if word in ["if", "ifdef", "ifndef"]:
    stack.add(PpNames(before: copyNames(current), sides: @[]))
  elif word in ["else", "elif", "elifdef", "elifndef"]:
    if stack.len == 0:
      return
    stack[^1].sides.add(copyNames(current))
    current = copyNames(stack[^1].before)
  elif word == "endif":
    if stack.len == 0:
      return
    var top = stack[^1]
    stack.setLen(stack.len - 1)
    top.sides.add(copyNames(current))
    current = copyNames(top.before)
    for side in top.sides:
      for name in side:
        current.incl(name)
