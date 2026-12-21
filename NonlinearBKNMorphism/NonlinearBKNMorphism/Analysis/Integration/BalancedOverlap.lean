import NonlinearBKNMorphism.Analysis.Integration.BalancedRegularity

/-!
# Coordinate changes for the integrated horizontal block

The overlap data concern the two source trivializations, the reference
measures and the projections of the source frame. We prove the
transformation law of the integrated bivector density and deduce the
compatibility of the base complex structures from the projected frame.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Filter
open scoped Manifold Topology

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


namespace VolumeAtlas

variable (A : VolumeAtlas σ τ)

/-- Coordinates of a tangent vector in a volume chart. -/
def tangentCoords (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source) :
    TangentSpace 𝓘(ℝ,B) s ≃L[ℝ] B := by
  let c := (A.patch i).chart
  have hy := c.map_source hs
  let f : B →L[ℝ] B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c s
  let e : B →L[ℝ] B := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c.symm (c s)
  refine { f with
    invFun := e
    continuous_toFun := f.continuous
    continuous_invFun := e.continuous
    left_inv := ?_
    right_inv := ?_ }
  · have hl : c.symm ∘ c =ᶠ[𝓝 s] id :=
      (c.open_source.eventually_mem hs).mono fun _ ht => c.left_inv ht
    have he := hl.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
    rw [mfderiv_comp s (A.inverse_diff i _ hy) (A.chart_diff i s hs), mfderiv_id] at he
    exact fun u => DFunLike.congr_fun he u
  · have hr : c ∘ c.symm =ᶠ[𝓝 (c s)] id :=
      (c.open_target.eventually_mem hy).mono fun _ ht => c.right_inv ht
    have hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) c (c.symm (c s)) := by
      rw [c.left_inv hs]
      exact A.chart_diff i s hs
    have he := hr.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
    rw [mfderiv_comp _ hd (A.inverse_diff i _ hy), mfderiv_id] at he
    intro u
    have h : (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) c (c.symm (c s)) : B →L[ℝ] B) (e u) = u :=
      DFunLike.congr_fun he u
    rwa [c.left_inv hs] at h

def baseChange (i j : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (hj : s ∈ (A.patch j).chart.source) : B ≃L[ℝ] B :=
  (A.tangentCoords i s hi).symm.trans (A.tangentCoords j s hj)

def baseAbsDet (e : B ≃L[ℝ] B) : ℝ := |(PositiveBivector.change A.basis e).det|

theorem baseAbsDet_pos (e : B ≃L[ℝ] B) : 0 < A.baseAbsDet e := by
  apply abs_pos.mpr
  rw [PositiveBivector.change, LinearMap.det_toMatrix]
  exact e.toLinearEquiv.isUnit_det'.ne_zero

theorem baseAbsDet_sq (e : B ≃L[ℝ] B) :
    (PositiveBivector.change A.basis e).det ^ 2 = A.baseAbsDet e ^ 2 := (sq_abs _).symm

end VolumeAtlas

namespace FiberBlocks

variable (P : FiberBlocks g A C π)

def lift (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) (y : F) : X :=
  (P.fiber i _ ((A.patch i).chart.map_source hi) y).val

theorem lift_fst (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) (y : F) :
    π (P.lift i s hi y) = s :=
  (P.fiber i _ ((A.patch i).chart.map_source hi) y).property.trans
    ((A.patch i).chart.left_inv hi)

theorem lift_inside (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (a : Fin C.count) (y : F) (hy : y ∈ (C.patch a).chart.source) :
    P.lift i s hi y ∈ (T.patch (P.patch i a)).chart.source :=
  P.inside _ _ ((A.patch i).chart.map_source hi) a y hy

/-- The change of fiber variables, the product rule for its volume
density and the change of coordinates of the projected source frame.
The factor in the volume rule uses reciprocal chart densities. -/
structure Overlap (i j : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (hj : s ∈ (A.patch j).chart.source) where
  e : F ≃ᵐ F
  same : ∀ y, P.lift j s hj (e y) = P.lift i s hi y
  weight : F → NNReal
  measurable : Measurable weight
  volume : MeasurePreserving e (δ.withDensity (fun y => weight y)) δ
  product : ∀ a b y, y ∈ (C.patch a).chart.source → e y ∈ (C.patch b).chart.source →
    let x := P.lift i s hi y
    A.baseAbsDet (A.baseChange i j s hi hj) * (weight y : ℝ) * (C.patch b).jac (e y) *
      (T.patch (P.patch i a)).jac x =
      (C.patch a).jac y * (T.patch (P.patch j b)).jac x
  frame : ∀ a b y, y ∈ (C.patch a).chart.source → e y ∈ (C.patch b).chart.source →
    ∀ r, let x := P.lift i s hi y
         let t := A.baseChange i j s hi hj
         t (g.v (P.patch i a) x r).1 = (g.v (P.patch j b) x r).1 ∧
         t (g.w (P.patch i a) x r).1 = (g.w (P.patch j b) x r).1

namespace Overlap
variable {P} {i j : Fin A.count} {s : S} {hi : s ∈ (A.patch i).chart.source}
    {hj : s ∈ (A.patch j).chart.source} (O : P.Overlap i j s hi hj)

theorem coefficient (q : B →L[ℝ] B →L[ℝ] ℝ) (y : F) :
    let t := A.baseChange i j s hi hj
    A.baseAbsDet t * (O.weight y • P.coefficient j ((A.patch j).chart s) q (O.e y)) =
    P.coefficient i ((A.patch i).chart s) (q.bilinearComp t.toContinuousLinearMap t.toContinuousLinearMap) y := by
  intro t
  let x := P.lift i s hi y
  obtain ⟨a,ha⟩ := C.covers y
  obtain ⟨b,hb⟩ := C.covers (O.e y)
  have hp := P.lift_inside i s hi a y ha
  have hr := P.lift_inside j s hj b _ hb
  rw [O.same] at hr
  have hs := P.coefficient_test i _ ((A.patch i).chart.map_source hi)
    (q.bilinearComp t.toContinuousLinearMap t.toContinuousLinearMap) a y ha
  have ht := P.coefficient_test j _ ((A.patch j).chart.map_source hj) q b _ hb
  change (T.patch (P.patch j b)).jac (P.lift j s hj (O.e y)) * _ =
    (C.patch b).jac _ * test (g := g) q _ (P.lift j s hj (O.e y)) at ht
  rw [O.same] at ht
  have hu : test (g := g) (q.bilinearComp t.toContinuousLinearMap t.toContinuousLinearMap) (P.patch i a) x =
      test (g := g) q (P.patch j b) x := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := O.frame a b y ha hb r
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe, x, t,
      h.1, h.2]
  apply mul_left_cancel₀ ((T.patch _).positive _ hp).ne'
  apply mul_left_cancel₀ ((T.patch _).positive _ hr).ne'
  change (T.patch (P.patch i a)).jac (P.lift i s hi y) * _ =
    (C.patch a).jac _ * test (g := g) _ _ (P.lift i s hi y) at hs
  dsimp [x] at hu
  rw [hs, hu, NNReal.smul_def, smul_eq_mul]
  calc
    _ = A.baseAbsDet t * (O.weight y : ℝ) *
        ((T.patch (P.patch j b)).jac x * P.coefficient j ((A.patch j).chart s) q (O.e y)) *
        (T.patch (P.patch i a)).jac x := by dsimp [x]; ring
    _ = _ := by
      dsimp [x]
      rw [ht]
      have h := O.product a b y ha hb
      dsimp [t]
      linear_combination test (g := g) q (P.patch j b) (P.lift i s hi y) * h

include O in
theorem push (q : B →L[ℝ] B →L[ℝ] ℝ) :
    let t := A.baseChange i j s hi hj
    A.baseAbsDet t * (∑ a, ∑ b, P.push j a b ((A.patch j).chart s) * q (A.basis a) (A.basis b)) =
      ∑ a, ∑ b, P.push i a b ((A.patch i).chart s) * q (t (A.basis a)) (t (A.basis b)) := by
  intro t
  have h := (P.coefficient_integral i _ ((A.patch i).chart.map_source hi) (q.bilinearComp t.toContinuousLinearMap t.toContinuousLinearMap)).2
  simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe] at h
  rw [← h, ← (P.coefficient_integral j _ ((A.patch j).chart.map_source hj) q).2,
    ← O.volume.integral_comp' _, integral_withDensity_eq_integral_smul O.measurable,
    ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (O.coefficient q))

include O in
theorem complex [Nonempty F] (D : P.ComplexProjection) (u : B) :
    A.baseChange i j s hi hj (D.J i s u) = D.J j s (A.baseChange i j s hi hj u) := by
  let y := Classical.arbitrary F
  obtain ⟨a,ha⟩ := C.covers y
  obtain ⟨b,hb⟩ := C.covers (O.e y)
  have hp := P.lift_inside i s hi a y ha
  have hr := P.lift_inside j s hj b _ hb
  rw [O.same] at hr
  have pi := D.pair i s hi a _ hp (P.lift_fst i s hi y)
  have pj := D.pair j s hj b _ hr (P.lift_fst i s hi y)
  have h := Submodule.mem_top (R := ℝ) (x := u)
  rw [← D.spans i a _ hp] at h
  induction h using Submodule.span_induction with
  | mem v hv =>
    rcases hv with (⟨r,rfl⟩ | ⟨r,rfl⟩)
    · rw [pi r, (O.frame a b y ha hb r).1, (O.frame a b y ha hb r).2, pj r]
    · dsimp only
      rw [← pi r, D.square i s hi, map_neg, (O.frame a b y ha hb r).1, pi r,
        (O.frame a b y ha hb r).2, ← pj r, D.square j s hj]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | smul _ _ _ h₁ => simp only [map_smul, h₁]

end Overlap
end FiberBlocks
end NonlinearBKNMorphism.Bochner
