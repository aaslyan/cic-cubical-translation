import CicCubical.CicL
import CicCubical.CcttL
import CicCubical.TransL
import CicCubical.IterSet
import CicCubical.TransS
import CicCubical.NonConservativity
import CicCubical.EpsElim
import CicCubical.ModelCore
import CicCubical.ReverseHSet

/-!
# Axiom Audit Gate (`AxiomCheck`)

Prints the exact axiom footprint of every headline theorem in `CicCubical`
across Stratum L (Phase 1), Stratum S (Phase 2), the classical Kan cubical-set
model core (Phase 3), and the reverse hSet translation / Stratum H separation
(Phase 4a).

- All Stratum L theorems (plus `CcttS.el_proof_irrel`, `CcttS.HasTypeCS.piEl_isProp`,
  `CcttS.HasTypeCS.uPath_isProp`, `TransS.fwdS_*`,
  `NonConservativity.ccttS_proves_empty1_eq_empty2*`, `ReverseHSet.cicS_uip`,
  `ReverseHSet.CcttHSet.el_proof_irrel`, and `ReverseHSet.homotopy_obstruction_cicS`)
  depend on **zero metatheory axioms**.
- Constructive `EpsElim.eps_elim_term` / `EpsElim.eps_elim` depend only on `[propext]`
  (in Lean's metatheory), and `ReverseHSet.bwdHSet_sound` / `ReverseHSet.bwdHSet_conv_sound`
  depend only on `[propext, Quot.sound]` in Lean's metatheory (note: their translated
  object-language `CicS` terms may invoke `CicS.choice` and `emAx`).
- Semantic / ZFC model theorems (at universe level `≤ 1`: `IterSet.*`,
  `NonConservativity.cicS_not_*`, `EpsElim.eps_elim_sharp`, `ModelCore.*`,
  `ReverseHSet.reverseSoundness_and_modelInvariance`, `ReverseHSet.homotopy_obstruction`)
  depend only on Lean 4's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- Phase 1: Stratum L (Theorem 1)
#print axioms CicCubical.CcttL.el_proof_irrel
#print axioms CicCubical.TransL.fwdL_sound
#print axioms CicCubical.TransL.fwdL_conv_sound
#print axioms CicCubical.TransL.bwdL_sound
#print axioms CicCubical.TransL.bwdL_conv_sound
#print axioms CicCubical.TransL.conservativityL_cic
#print axioms CicCubical.TransL.conservativityL_cctt
#print axioms CicCubical.TransL.conservativityL

-- Phase 2: Stratum S — Iterative Sets & Forward Soundness (Theorem 2)
#print axioms CicCubical.IterSet.V.ext
#print axioms CicCubical.IterSet.U_empty_ext
#print axioms CicCubical.IterSet.eps_exists_from_ac
#print axioms CicCubical.CcttS.el_proof_irrel
#print axioms CicCubical.CcttS.HasTypeCS.piEl_isProp
#print axioms CicCubical.CcttS.HasTypeCS.uPath_isProp
#print axioms CicCubical.TransS.fwdS_sound
#print axioms CicCubical.TransS.fwdS_defConv_sound
#print axioms CicCubical.TransS.fwdS_pathConv_sound
#print axioms CicCubical.TransS.fwdS_cast_sound

-- Phase 2: Stratum S — Non-Conservativity on Type Equality (Theorem 3a)
#print axioms CicCubical.NonConservativity.ccttS_proves_empty1_eq_empty2_path
#print axioms CicCubical.NonConservativity.ccttS_proves_empty1_eq_empty2
#print axioms CicCubical.NonConservativity.cicS_not_proves_empty1_eq_empty2
#print axioms CicCubical.NonConservativity.cicS_not_refutes_empty1_eq_empty2
#print axioms CicCubical.NonConservativity.nonConservativity_empty_types

-- Phase 2: Stratum S — Formal ε-Elimination & Sharpness Counterexample (Theorems 4a & 4b)
#print axioms CicCubical.EpsElim.eps_elim_term
#print axioms CicCubical.EpsElim.eps_elim
#print axioms CicCubical.EpsElim.eps_elim_sharp

-- Phase 3: Classical Kan Cubical-Set Model Structural Core (Theorem 5)
#print axioms CicCubical.ModelCore.presheaf_lem_obstruction
#print axioms CicCubical.ModelCore.empty_strict_initial
#print axioms CicCubical.ModelCore.empty_sec_strict_eta
#print axioms CicCubical.ModelCore.empty_x1_locality
#print axioms CicCubical.ModelCore.el_strict_irrel
#print axioms CicCubical.ModelCore.kan_inhab_iff_zeroVertex
#print axioms CicCubical.ModelCore.kan_inhab_restrict_iff
#print axioms CicCubical.ModelCore.kan_hprop_bool_classifier
#print axioms CicCubical.ModelCore.kan_strictProp_lem
#print axioms CicCubical.ModelCore.kan_hprop_dec_splitting
#print axioms CicCubical.ModelCore.hset_ac
#print axioms CicCubical.ModelCore.bz_loop_ne_refl
#print axioms CicCubical.ModelCore.modelCore_summary

-- Phase 4a: Reverse hSet Translation, Type-Equality-Free Conservativity, & Stratum H Separation (Theorems 6a, 3b, 6b)
#print axioms CicCubical.ReverseHSet.cicS_uip
#print axioms CicCubical.ReverseHSet.CcttHSet.el_proof_irrel
#print axioms CicCubical.ReverseHSet.bwdHSet_sound
#print axioms CicCubical.ReverseHSet.bwdHSet_conv_sound
#print axioms CicCubical.ReverseHSet.eval_noUnivOrEmpty2_eq
#print axioms CicCubical.ReverseHSet.reverseSoundness_and_modelInvariance
#print axioms CicCubical.ReverseHSet.homotopy_obstruction_cicS
#print axioms CicCubical.ReverseHSet.homotopy_obstruction
