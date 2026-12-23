import Jackson
import Lean.Util.CollectAxioms

-- The two public forms of Theorem 1 and a cross-section of the paper.
#check Jackson.jackson_large
#check Jackson.jackson_finite
#print Jackson.JacksonLarge
#print Jackson.Host
#print Jackson.Path
#print Jackson.Cycle
#print Jackson.LongCycle
#print Jackson.DegreeGroups
#print axioms Jackson.jackson_large
#print axioms Jackson.jackson_finite
#print axioms Jackson.Sharpness.sharp_unbounded
#print axioms Jackson.Sharpness.long_path
#print axioms Jackson.Menger.sets
#print axioms Jackson.Menger.terminals
#print axioms Jackson.ExactDescent.Qualifies.lemma2
#print axioms Jackson.ExactDescent.Qualifies.access
#print axioms Jackson.exists_two_entrances
#print axioms Jackson.ExactDescent.Qualifies.exterior
#print axioms Jackson.proposition6
#print axioms Jackson.Circle.TwoClassMinimum.ancestors_bound
#print axioms Jackson.Circle.LocalDeletion.gaps
#print axioms Jackson.Circle.LocalDeletion.opening
#print axioms Jackson.Circle.TwoClassMinimum.first_impossible
#print axioms Jackson.lemma11
#print axioms Jackson.lemma12
#print axioms Jackson.Substitution.active_grid
#print axioms Jackson.Substitution.three_columns
#print axioms Jackson.Substitution.column_return
#print axioms Jackson.sublinear_iff
#print axioms Jackson.lemma14
#print axioms Jackson.DegreeGroups.join
#print axioms Jackson.DegreeGroups.join_cut
#print axioms Jackson.proposition15
#print axioms Jackson.proposition15_eventually
#print axioms Jackson.lemma16
#print axioms Jackson.lemma17
#print axioms Jackson.proposition18_eventually
#print axioms Jackson.lemma19_eventually
#print axioms Jackson.lemma19_explicit

-- Traverse every project module, including results outside the dependency
-- closure of Theorem 1. Fail on any extra axiom or unsafe declaration.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Jackson).isPrefixOf mod then
      modules := modules + 1
      for info in data.constants do
        if info.isUnsafe then
          throwError "unsafe declaration {info.name}"
        if let .axiomInfo _ := info then
          throwError "local axiom {info.name}"
        if let .thmInfo _ := info then
          count := count + 1
          for ax in ← collectAxioms info.name do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{info.name} uses {ax}"
  if modules != 126 then throwError "Expected 126 project modules, found {modules}"
  if count == 0 then throwError "No theorems found"
  IO.println s!"Checked {count} theorem declarations in {modules} project modules."
