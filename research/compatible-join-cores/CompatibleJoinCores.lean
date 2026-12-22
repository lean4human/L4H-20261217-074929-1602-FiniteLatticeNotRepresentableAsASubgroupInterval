-- SPDX-License-Identifier: CC-BY-4.0
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace CompatibleJoinCores

open Subgroup

variable {G I : Type*} [Group G]

private theorem centralizer_bot_of_unique_minimal
    (N : Subgroup G) [N.Normal]
    (least : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K)
    (nontrivial : N ≠ ⊥)
    (centerless : N ⊓ centralizer (N : Set G) = ⊥) :
    centralizer (N : Set G) = ⊥ := by
  by_contra h
  have included := least (centralizer (N : Set G)) inferInstance h
  exact nontrivial (by simpa only [inf_eq_left.mpr included] using centerless)

private theorem centralizes_of_disjoint_normalizing
    (C E : Subgroup G) (ce : C ≤ normalizer (E : Set G))
    (ec : E ≤ normalizer (C : Set G)) (disjoint : C ⊓ E = ⊥) :
    C ≤ centralizer (E : Set G) := by
  apply commutator_eq_bot_iff_le_centralizer.mp
  apply le_bot_iff.mp
  rw [← disjoint]
  exact le_inf (le_normalizer_iff_commutator_le_left.mp ec)
    (le_normalizer_iff_commutator_le_right.mp ce)

/-- The post-quotient step of Lemma 10.9. The transported subgroups
generate the unique minimal normal subgroup, which has trivial center. -/
theorem iInf_eq_bot_of_compatible_join
    (A N : Subgroup G) [N.Normal] (U C E : I → Subgroup G)
    (least : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K)
    (centerless : N ⊓ centralizer (N : Set G) = ⊥)
    (inside : ∀ i, E i ≤ N) (oneNontrivial : ∃ i, E i ≠ ⊥)
    (localJoin : ∀ i, A ⊔ E i = U i)
    (generates : (⨆ i, U i) = ⊤)
    (coresInside : ∀ i, C i ≤ U i)
    (normalE : ∀ i, U i ≤ normalizer (E i : Set G))
    (normalC : ∀ i, U i ≤ normalizer (C i : Set G))
    (disjoint : ∀ i, C i ⊓ E i = ⊥) :
    (⨅ i, C i) = ⊥ := by
  let M := ⨆ i, E i
  have Mnontrivial : M ≠ ⊥ := by
    obtain ⟨i, h⟩ := oneNontrivial
    intro zero
    apply h
    exact le_bot_iff.mp (zero ▸ le_iSup E i)
  have localIncluded (i : I) : E i ≤ U i := (localJoin i) ▸ le_sup_right
  have Anormalizes : A ≤ normalizer (M : Set G) :=
    (le_iInf fun i => ((localJoin i) ▸ le_sup_left).trans (normalE i)).trans
      (iInf_normalizer_le_normalizer_iSup E)
  have joint : A ⊔ M = ⊤ := by
    apply top_le_iff.mp
    rw [← generates]
    exact iSup_le fun i => (localJoin i) ▸ sup_le_sup_left (le_iSup E i) A
  have Mnormal : M.Normal := normalizer_eq_top_iff.mp
    (top_le_iff.mp (joint ▸ sup_le Anormalizes le_normalizer))
  have MeqN : M = N := (iSup_le inside).antisymm (least M Mnormal Mnontrivial)
  have Nnontrivial : N ≠ ⊥ := MeqN ▸ Mnontrivial
  have commutes : M ≤ centralizer ((⨅ i, C i : Subgroup G) : Set G) := by
    apply iSup_le
    intro i
    apply le_centralizer_iff.mp
    exact (iInf_le C i).trans (centralizes_of_disjoint_normalizing (C i) (E i)
      ((coresInside i).trans (normalE i)) ((localIncluded i).trans (normalC i)) (disjoint i))
  rw [MeqN] at commutes
  exact le_bot_iff.mp ((centralizer_bot_of_unique_minimal N least Nnontrivial centerless) ▸
    le_centralizer_iff.mp commutes)

/-- A trivial intersection after quotienting gives equality of the
original intersection with the quotient kernel. -/
theorem iInf_eq_of_quotient (K : Subgroup G) [K.Normal] (C : I → Subgroup G)
    (kernelIncluded : ∀ i, K ≤ C i)
    (imagesTrivial : (⨅ i, (C i).map (QuotientGroup.mk' K)) = ⊥) :
    (⨅ i, C i) = K := by
  refine le_antisymm ?_ (le_iInf kernelIncluded)
  intro g hg
  have inImages : QuotientGroup.mk' K g ∈ ⨅ i, (C i).map (QuotientGroup.mk' K) :=
    mem_iInf.mpr fun i => mem_map_of_mem _ (mem_iInf.mp hg i)
  rw [imagesTrivial] at inImages
  have inKernel : g ∈ (QuotientGroup.mk' K).ker := mem_bot.mp inImages
  rwa [QuotientGroup.ker_mk'] at inKernel

end CompatibleJoinCores

#print axioms CompatibleJoinCores.iInf_eq_bot_of_compatible_join
#print axioms CompatibleJoinCores.iInf_eq_of_quotient
