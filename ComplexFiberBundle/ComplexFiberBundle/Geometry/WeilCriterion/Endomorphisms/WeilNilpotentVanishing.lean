import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilLocalFiltration
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilKernelCover
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilFlagCorrection
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilPowerTrace
import ComplexFiberBundle.Geometry.WeilCriterion.Endomorphisms.WeilTraceExtension

/-! # Vanishing of the nilpotent Atiyah trace test on a complex curve

The kernel filtration of a nilpotent endomorphism can jump in rank.
Use holomorphic extensions of the generic kernel projections and their
derivatives to form local one-forms. Their required coboundary identity
holds off the centers of the patches, hence everywhere by continuity.
No existence theorem for holomorphic adapted flags is needed.
-/

noncomputable section

open TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι V : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (e : CurveFrames O J) {A : Bundle O V} (N : Hom A A)

/-- A single exceptional point per patch is allowed. The powers through
the fiber dimension exhaust the filtration by Cayley–Hamilton. -/
theorem trace_exact_of_projections (nil : ∀ i s, s ∈ O i → IsNilpotent (N.matrix i s))
    (c : ι → S) (P : ι → ℕ → S → V →L[ℂ] V)
    (hol : ∀ i n, MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] V) (P i n) (O i))
    (proj : ∀ i t, t ∈ O i → t ≠ c i → ∀ n ≤ Module.finrank ℂ V, ∀ x,
      ((N.matrix i t)^n) (P i n t x) = 0 ∧ (((N.matrix i t)^n) x = 0 → P i n t x = x)) :
    ScalarExact O J ((atiyah e A).test N) := by
  let tr : (V →L[ℂ] V) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  let C := fun i => flagCorrection e (P i) (Module.finrank ℂ V) i
  let b := fun i s => tr.comp (((N.matrix i s).postcomp V).comp (C i s))
  refine scalarExact_of_off_centers e N c b ?_ ?_
  · intro i s hs
    have hm := (N.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs)
    have hc := (flagCorrection_hol e (P i) (Module.finrank ℂ V) (hol i)).mdifferentiableAt
      ((O i).isOpen.mem_nhds hs)
    exact ((mdifferentiableAt_const (c := tr)).clm_comp
      ((hm.clm_postcomp (F₁ := V)).clm_comp hc)).mdifferentiableWithinAt
  intro i j s hi hj nei nej v
  have inv : ∀ x, A.T i j s (A.T j i s x) = x :=
    fun x => (A.cocycle j i j s hj hi hj x).trans (A.refl j s hj x)
  have inv' : ∀ x, A.T j i s (A.T i j s x) = x :=
    fun x => (A.cocycle i j i s hi hj hi x).trans (A.refl i s hi x)
  have conj : (A.T j i s).comp ((N.matrix j s).comp (A.T i j s)) = N.matrix i s := by
    apply ContinuousLinearMap.ext
    intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, N.comm i j s hi hj, inv']
  have eq := trace_power_correction (N.matrix j s) (A.T i j s) (A.T j i s)
    (e.D i (A.T i j) s v) (C i s v) (C j s (J i j s v)) inv inv' (nil j s hj)
    (fun n hn => N.power_defect e i j s hi hj v n _ _
      (flagCorrection_preserves e N (hol i) (proj i) hi nei v n hn)
      (flagCorrection_preserves e N (hol j) (proj j) hj nej (J i j s v) n hn))
  rw [conj] at eq
  exact eq

/-- Nilpotent endomorphisms annihilate the Atiyah class under the
trace pairing, without an adapted-frame or constant-rank hypothesis. -/
theorem nilpotent_trace_exact (nil : ∀ i s, s ∈ O i → IsNilpotent (N.matrix i s)) :
    ScalarExact O J ((atiyah e A).test N) := by
  let κ := Σ i, ↥(O i : Set S)
  let r := fun a : κ => a.1
  let c := fun a : κ => a.2.val
  choose U P sub center hol proj using fun a : κ =>
    e.power_projection_cover N (Module.finrank ℂ V) a.2.property
  have covers (i : ι) (s : S) (hs : s ∈ O i) : ∃ a, r a = i ∧ s ∈ U a :=
    ⟨⟨i,s,hs⟩,rfl,center ⟨i,s,hs⟩⟩
  apply scalarExact_of_subdivision r covers
  exact trace_exact_of_projections (e.restrict r sub) (N.restrict r sub)
    (fun a t ht => nil (r a) t (sub a ht)) c P hol proj

end NonlinearHodge.PaperGeometry.Weil.Remak
