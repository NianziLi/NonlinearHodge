import NonlinearBKNMorphism.Cohomology.Dolbeault.AnalyticResolution
import Mathlib.Topology.PartitionOfUnity

/-! # The degree-one Čech contraction for smooth coefficient sections

A partition of unity produces primitives for arbitrary Čech one-cocycles.
The only regularity used, besides locality, is closure of the coefficients
under multiplication by each individual weight. -/
namespace NonlinearHodge.PaperGeometry.PartitionContraction

open TopologicalSpace CoverDolbeault
open scoped BigOperators

universe u v
variable {X : TopCat.{u}} {ι : Type v} {F : X → Type u}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  (P : Forms F) (U : OpenCover X ι)
  (ρ : PartitionOfUnity ι X Set.univ)

/-- Multiplication by a partition weight preserves regularity on every open. -/
def WeightRegular : Prop :=
  ∀ (k : ι) (O : Opens X) (s : Section P O),
    (fun x : O => (ρ k x.val : ℂ) • s.val x) ∈ P.regular O

/-- Outside the domain of the first index take zero. Only active indices
contribute to the weighted sum. -/
noncomputable def term (c : C1 P U) (k i : ι) : Raw F (U.U i) := by
  classical
  exact fun x => if h : x.val ∈ U.U k then
    (ρ k x.val : ℂ) • (c k i).val ⟨x.val, h, x.property⟩ else 0

noncomputable def primitive (c : C1 P U) (i : ι) : Raw F (U.U i) :=
  fun x => ∑ k ∈ ρ.finsupport x.val, term P U ρ c k i x

theorem primitive_regular (hρ : ρ.IsSubordinate (fun i => (U.U i : Set X)))
    (loc : AnalyticResolution.Local P) (mul : WeightRegular P ρ) (c : C1 P U) (i : ι) :
    primitive P U ρ c i ∈ P.regular (U.U i) := by
  classical
  apply loc
  intro x
  obtain ⟨I, N, hN, hDomains, hActive⟩ :=
    PartitionOfUnity.exists_finset_nhds_support_subset hρ (fun j => (U.U j).isOpen) x.val
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.mp hN
  let V : Opens X := ⟨O, hO⟩ ⊓ U.U i
  have hVi : V ≤ U.U i := inf_le_right
  have hVN : (V : Set X) ⊆ N := fun _ hy => hON hy.1
  have hVk (k : ι) (hk : k ∈ I) : V ≤ U.U k := by
    intro y hy
    exact Set.mem_iInter₂.mp (hDomains (hVN hy)) k hk
  refine ⟨V, ⟨hxO, x.property⟩, hVi, ?_⟩
  have e : restrictFn hVi (primitive P U ρ c i) =
      ∑ k ∈ I, restrictFn hVi (term P U ρ c k i) := by
    funext y
    simp only [Finset.sum_apply]
    change (∑ k ∈ ρ.finsupport y.val, term P U ρ c k i ⟨y.val, hVi y.property⟩) =
      ∑ k ∈ I, term P U ρ c k i ⟨y.val, hVi y.property⟩
    apply Finset.sum_subset
    · intro k hk
      exact hActive y.val (hVN y.property) ((ρ.mem_finsupport y.val).mp hk)
    · intro k _ hk
      have hz : ρ k y.val = 0 := by
        by_contra hn
        exact hk ((ρ.mem_finsupport _).2 hn)
      simp [term, hz]
  rw [e]
  apply (P.regular V).sum_mem
  intro k hk
  let hInt : V ≤ U.U k ⊓ U.U i := le_inf (hVk k hk) hVi
  have hterm : restrictFn hVi (term P U ρ c k i) =
      fun y : V => (ρ k y.val : ℂ) • (restrict P hInt (c k i)).val y := by
    funext y
    have hyk : y.val ∈ U.U k := hVk k hk y.property
    change (if h : y.val ∈ U.U k then (ρ k y.val : ℂ) •
      (c k i).val ⟨y.val, h, hVi y.property⟩ else (0 : F y.val)) = _
    rw [dif_pos hyk]
    rfl
  rw [hterm]
  exact mul k V (restrict P hInt (c k i))

/-- On an overlap the difference of the two primitives is the prescribed
cocycle. The alternating Čech differential fixes the sign. -/
theorem primitive_sub (hρ : ρ.IsSubordinate (fun i => (U.U i : Set X)))
    (c : C1 P U) (hc : delta1 P U c = 0) (i j : ι) (x : ↥(U.U i ⊓ U.U j)) :
    primitive P U ρ c j ⟨x.val, x.property.2⟩ -
      primitive P U ρ c i ⟨x.val, x.property.1⟩ = (c i j).val x := by
  classical
  simp only [primitive, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k ∈ ρ.finsupport x.val, (ρ k x.val : ℂ) • (c i j).val x := by
      apply Finset.sum_congr rfl
      intro k hk
      have hxk : x.val ∈ U.U k := hρ k (subset_closure ((ρ.mem_finsupport _).1 hk))
      let y : ↥((U.U k ⊓ U.U i) ⊓ U.U j) := ⟨x.val, ⟨hxk, x.property.1⟩, x.property.2⟩
      have hz := congrArg (fun d : C2 P U => (d k i j).val y) hc
      change (c i j).val x - (c k j).val ⟨x.val, hxk, x.property.2⟩ +
        (c k i).val ⟨x.val, hxk, x.property.1⟩ = 0 at hz
      have hsub : (c k j).val ⟨x.val, hxk, x.property.2⟩ -
          (c k i).val ⟨x.val, hxk, x.property.1⟩ = (c i j).val x := by
        apply sub_eq_zero.mp
        calc
          _ = -((c i j).val x - (c k j).val ⟨x.val, hxk, x.property.2⟩ +
                (c k i).val ⟨x.val, hxk, x.property.1⟩) := by abel
          _ = 0 := by rw [hz, neg_zero]
      simp only [term, dif_pos hxk, ← smul_sub, hsub]
    _ = _ := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, ρ.sum_finsupport (Set.mem_univ _)]
      simp

/-- Every regular Čech one-cocycle is a coboundary for this cover. -/
theorem coboundary_of_cocycle (hρ : ρ.IsSubordinate (fun i => (U.U i : Set X)))
    (loc : AnalyticResolution.Local P) (mul : WeightRegular P ρ) (c : C1 P U)
    (hc : delta1 P U c = 0) : ∃ a : C0 P U, delta0 P U a = c := by
  let a : C0 P U := fun i => ⟨primitive P U ρ c i, primitive_regular P U ρ hρ loc mul c i⟩
  refine ⟨a, ?_⟩
  funext i j
  apply Subtype.ext
  funext x
  exact primitive_sub P U ρ hρ c hc i j x

end NonlinearHodge.PaperGeometry.PartitionContraction
