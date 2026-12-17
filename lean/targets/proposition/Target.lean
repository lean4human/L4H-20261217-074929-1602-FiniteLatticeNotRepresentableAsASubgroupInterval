import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Basic.Finite.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Hom.Basic

def wishpool_target_prop : Prop :=
  ∃ (L : Type) (_ : Lattice L) (_ : Finite L) (_ : Nonempty L),
    ¬ ∃ (G : Type) (_ : Group G) (_ : Finite G) (H K : Subgroup G),
      H ≤ K ∧ Nonempty (L ≃o Set.Icc H K)