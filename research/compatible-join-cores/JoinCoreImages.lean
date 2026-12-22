-- SPDX-License-Identifier: CC-BY-4.0
import CompatibleJoinCores
import Mathlib.Data.Finset.Lattice.Basic

namespace CompatibleJoinCores

open Subgroup

variable {A B G I : Type*} [Group A] [Group B] [Group G]

/-- Intersecting two normal subgroups retains a common perfect subgroup of their images. -/
theorem perfect_le_image_inf (α : A →* B) (P : Subgroup B) (perfect : ⁅P, P⁆ = P)
    (C D : Subgroup A) [C.Normal] [D.Normal]
    (inC : P ≤ C.map α) (inD : P ≤ D.map α) :
    P ≤ (C ⊓ D).map α := by
  calc
    P = ⁅P, P⁆ := perfect.symm
    _ ≤ ⁅C.map α, D.map α⁆ := commutator_mono inC inD
    _ = (⁅C, D⁆ : Subgroup A).map α := (map_commutator C D α).symm
    _ ≤ (C ⊓ D).map α := map_mono (commutator_le_inf C D)

/-- A common perfect subgroup survives the images of a finite intersection. -/
theorem perfect_le_image_iInf [Fintype I] [Nonempty I]
    (α : A →* B) (P : Subgroup B) (perfect : ⁅P, P⁆ = P)
    (C : I → Subgroup A) (normal : ∀ i, (C i).Normal)
    (images : ∀ i, P ≤ (C i).map α) :
    P ≤ (⨅ i, C i).map α := by
  classical
  have range : P ≤ (⊤ : Subgroup A).map α := by
    let i := Classical.choice (inferInstance : Nonempty I)
    exact (images i).trans (map_mono le_top)
  have onFinset (s : Finset I) : (s.inf C).Normal ∧ P ≤ (s.inf C).map α := by
    induction s using Finset.induction_on with
    | empty => simpa using (show (⊤ : Subgroup A).Normal ∧
        P ≤ (⊤ : Subgroup A).map α from ⟨inferInstance, range⟩)
    | insert i s absent ih =>
      rw [Finset.inf_insert]
      let _ : (C i).Normal := normal i
      let _ : (s.inf C).Normal := ih.1
      exact ⟨inferInstance, perfect_le_image_inf α P perfect (C i) (s.inf C) (images i) ih.2⟩
  simpa only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_pos] using (onFinset Finset.univ).2

/-- An intersection of cores retains a common perfect image under the lower
subgroup's extension homomorphism. -/
theorem perfect_le_joined_core_image [Fintype I] [Nonempty I]
    (A K : Subgroup G) (C : I → Subgroup G)
    (coreEquality : (⨅ i, C i) = K)
    (α : A →* B) (P : Subgroup B) (perfect : ⁅P, P⁆ = P)
    (normalized : ∀ i, A ≤ normalizer (C i : Set G))
    (images : ∀ i, P ≤ ((C i).subgroupOf A).map α) :
    P ≤ (K.subgroupOf A).map α := by
  have identification : (⨅ i, (C i).subgroupOf A) = K.subgroupOf A := by
    ext x
    change x ∈ (⨅ i, (C i).subgroupOf A) ↔ (x : G) ∈ K
    rw [← coreEquality]
    simp only [mem_iInf, mem_subgroupOf]
  rw [← identification]
  exact perfect_le_image_iInf α P perfect (fun i => (C i).subgroupOf A)
    (fun i => normal_subgroupOf_of_le_normalizer (normalized i)) images


private theorem sup_inf_eq_of_le_of_supplement
    (A U N : Subgroup G) [N.Normal] (included : A ≤ U)
    (supplement : A ⊔ N = ⊤) :
    A ⊔ (U ⊓ N) = U := by
  refine le_antisymm (sup_le included inf_le_left) ?_
  intro g hg
  obtain ⟨a, ha, n, hn, rfl⟩ := mem_sup_of_normal_right.mp
    (show g ∈ A ⊔ N by simp [supplement])
  have hnU : n ∈ U := by
    simpa using U.mul_mem (U.inv_mem (included ha)) hg
  exact mul_mem_sup ha (show n ∈ U ⊓ N from ⟨hnU, hn⟩)

/-- In the ambient group of a proper join, the equal-type transport identity
`C i ⊓ N = K` supplies disjoint local subgroups after quotienting by `K`. -/
theorem iInf_eq_of_equal_type_transport
    (A N K : Subgroup G) [N.Normal] [K.Normal] (U C : I → Subgroup G)
    (supplement : A ⊔ N = ⊤)
    (included : ∀ i, A ≤ U i) (coreInside : ∀ i, C i ≤ A)
    (generates : (⨆ i, U i) = ⊤) (strict : ∃ i, A < U i)
    (coreNormalized : ∀ i, U i ≤ normalizer (C i : Set G))
    (transport : ∀ i, C i ⊓ N = K)
    (least : ∀ S : Subgroup (G ⧸ K), S.Normal → S ≠ ⊥ →
      N.map (QuotientGroup.mk' K) ≤ S)
    (centerless : N.map (QuotientGroup.mk' K) ⊓
      centralizer (N.map (QuotientGroup.mk' K) : Set (G ⧸ K)) = ⊥) :
    (⨅ i, C i) = K := by
  let q := QuotientGroup.mk' K
  let E : I → Subgroup G := fun i => U i ⊓ N
  have kernel : q.ker = K := QuotientGroup.ker_mk' K
  have onto : Function.Surjective q := QuotientGroup.mk'_surjective K
  have KC (i : I) : K ≤ C i := (transport i) ▸ inf_le_left
  have KE (i : I) : K ≤ E i := le_inf
    ((KC i).trans ((coreInside i).trans (included i))) ((transport i) ▸ inf_le_right)
  have localJoin (i : I) : A ⊔ E i = U i :=
    sup_inf_eq_of_le_of_supplement A (U i) N (included i) supplement
  have eNormal (i : I) : U i ≤ normalizer (E i : Set G) :=
    (le_inf le_normalizer le_normalizer_of_normal).trans (inf_normalizer_le_normalizer_inf)
  have disjoint (i : I) : (C i).map q ⊓ (E i).map q = ⊥ := by
    apply comap_injective onto
    have ker_le_C : q.ker ≤ C i := by simpa only [kernel] using KC i
    have ker_le_E : q.ker ≤ E i := by simpa only [kernel] using KE i
    rw [comap_inf, MonoidHom.comap_bot, comap_map_eq_self ker_le_C,
      comap_map_eq_self ker_le_E, kernel]
    exact le_antisymm
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (transport i).le)
      (le_inf (KC i) (KE i))
  have someNontrivial : ∃ i, (E i).map q ≠ ⊥ := by
    obtain ⟨i, hi⟩ := strict
    refine ⟨i, fun zero => hi.not_ge ?_⟩
    have E_le_K : E i ≤ K := kernel ▸ ((Subgroup.map_eq_bot_iff (E i)).mp zero)
    rw [← localJoin i]
    exact sup_le le_rfl (E_le_K.trans ((KC i).trans (coreInside i)))
  let _ : (N.map q).Normal := (inferInstance : N.Normal).map q onto
  apply iInf_eq_of_quotient K C KC
  exact iInf_eq_bot_of_compatible_join (A.map q) (N.map q)
    (fun i => (U i).map q) (fun i => (C i).map q) (fun i => (E i).map q)
    least centerless (fun _ => map_mono inf_le_right) someNontrivial
    (fun i => by rw [← Subgroup.map_sup, localJoin i])
    (by rw [← map_iSup, generates, map_top_of_surjective q onto])
    (fun i => map_mono ((coreInside i).trans (included i)))
    (fun i => (map_mono (eNormal i)).trans (le_normalizer_map q))
    (fun i => (map_mono (coreNormalized i)).trans (le_normalizer_map q))
    disjoint

end CompatibleJoinCores

#print axioms CompatibleJoinCores.perfect_le_image_iInf
#print axioms CompatibleJoinCores.perfect_le_joined_core_image

#print axioms CompatibleJoinCores.iInf_eq_of_equal_type_transport
