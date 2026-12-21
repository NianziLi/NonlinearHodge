import NonlinearBKNMorphism.Geometry.ComplexBundles.ProductHorizontalLift
import NonlinearBKNMorphism.Geometry.ComplexBundles.VerticalTypeProjection
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothQuotientMorphismCoordinates

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.Foundations.VerticalTypeProjection
open QuotientCoordinates

namespace Trivialization

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, eq:quot_exact_seq near line 434.
This is the vertical coordinate in the local product splitting used for
Lemma 2.4. Smoothness is tested in independently chosen quotient and
holomorphic vertical frames on the source of the trivialization. -/

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

private theorem smoothScaledAddAt {x : X}
    {a b : (y : X) → ComplexTangent B V y} (c : ℂ)
    (ha : SmoothComplexAt B V a x) (hb : SmoothComplexAt B V b x) :
    SmoothComplexAt B V (fun y => c • a y + b y) x := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨har, hai⟩ := ha
  obtain ⟨hbr, hbi⟩ := hb
  unfold SmoothTangentAt at har hai hbr hbi
  have hc (r : ℝ) : SmoothValueAt 𝓘(ℝ, B × V) (fun _ : X => r) x :=
    contMDiffAt_const
  constructor
  · change SmoothTangentAt B V (fun y => vr (c • a y) + vr (b y)) x
    unfold SmoothTangentAt
    simp only [realPart_scale, map_add, map_sub, map_smul]
    exact ((smoothScaleAt (hc c.re) har).sub (smoothScaleAt (hc c.im) hai)).add hbr
  · change SmoothTangentAt B V (fun y => vi (c • a y) + vi (b y)) x
    unfold SmoothTangentAt
    simp only [imagPart_scale, map_add, map_smul]
    exact ((smoothScaleAt (hc c.re) hai).add (smoothScaleAt (hc c.im) har)).add hbi

private theorem smoothFromGerm {x : X}
    {a b : (y : X) → ComplexTangent B V y}
    (ha : SmoothComplexAt B V a x) (hab : ∀ᶠ y in 𝓝 x, b y = a y) :
    SmoothComplexAt B V b x := by
  obtain ⟨hr, hi⟩ := ha
  unfold SmoothTangentAt at hr hi
  constructor
  · unfold SmoothTangentAt
    apply hr.congr_of_eventuallyEq
    filter_upwards [hab] with y hy
    rw [hy]
  · unfold SmoothTangentAt
    apply hi.congr_of_eventuallyEq
    filter_upwards [hab] with y hy
    rw [hy]

private theorem smoothMappedColumns {x : X} {m : ℕ}
    (L : (y : X) → CVec B →ₗ[ℂ] ComplexTangent B V y)
    (u : Fin m → X → CVec B) (c : Column m)
    (hu : ∀ i, SmoothComplexAt B V (fun y => L y (u i y)) x) :
    SmoothComplexAt B V (fun y => L y (∑ i : Fin m, c i • u i y)) x := by
  have hs (s : Finset (Fin m)) :
      SmoothComplexAt B V (fun y => L y (∑ i ∈ s, c i • u i y)) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, map_zero]
      have hz : SmoothTangentAt B V (fun y : X => (0 : RealT B V y)) x := by
        unfold SmoothTangentAt
        simp only [map_zero]
        exact contMDiffAt_const
      exact ⟨hz, hz⟩
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, map_add, map_smul]
      exact smoothScaledAddAt (c i) (hu i) ih
  exact hs Finset.univ

variable (P : ComplexFiberBundleOver B V X S Y) {W : Set S}
  {e : OpenPartialHomeomorph X (S × Y)}

/-- The horizontal lift is smooth on both blocks of a complexified base frame. -/
private theorem smoothLiftOnFrame
    (he : SmoothTrivialization (B := B) (V := V) P.f W e)
    (A : QuotientCoordinates.Patch P) {x : X}
    (hx : x ∈ e.source) (ha : x ∈ A.dom)
    (d : Column A.n × Column A.n) :
    SmoothComplexAt B V (fun y => h (B := B) (V := V) e y (A.sMap y d)) x := by
  have hs (i : Fin A.n) :
      SmoothComplexAt B V (fun y => h (B := B) (V := V) e y (A.u i y)) x :=
    smoothLift P he hx (A.u i) (A.uSmooth x ha i)
  have ht (i : Fin A.n) :
      SmoothComplexAt B V (fun y => h (B := B) (V := V) e y
        (barV (A.u i y))) x := by
    obtain ⟨hr, hi⟩ := hs i
    refine ⟨hr, ?_⟩
    change SmoothTangentAt B V
      (fun y => H B V e y (-(vi (A.u i y)))) x
    unfold SmoothTangentAt at hi ⊢
    simp only [map_neg]
    exact hi.neg
  have hl := smoothMappedColumns (h (B := B) (V := V) e)
    (fun i y => barV (A.u i y)) d.1 ht
  have hr := smoothMappedColumns (h (B := B) (V := V) e) A.u d.2 hs
  change SmoothComplexAt B V (fun y => h (B := B) (V := V) e y
    ((∑ i : Fin A.n, d.1 i • barV (A.u i y)) +
      (∑ i : Fin A.n, d.2 i • A.u i y))) x
  simp only [map_add]
  simpa only [one_smul] using smoothScaledAddAt 1 hl hr

/-- Subtracting the horizontal lift of the differential leaves a vertical vector. -/
theorem productRemainder_mem
    (he : SmoothTrivialization (B := B) (V := V) P.f W e)
    {x : X} (hx : x ∈ e.source) (w : ComplexTangent B V x) :
    w - h (B := B) (V := V) e x (fiberDifferential P x w) ∈
      complexVertical P x := by
  change fiberDifferential P x
    (w - h (B := B) (V := V) e x (fiberDifferential P x w)) = 0
  rw [map_sub, liftRightInverse P he hx, sub_self]

/-- Extension by zero allows the section criterion for the vertical projection
 to be applied to representatives defined on the whole base manifold X. -/
private def verticalRemainder
    (he : SmoothTrivialization (B := B) (V := V) P.f W e) (x : X) :
    ComplexTangent B V x →ₗ[ℂ] complexVertical P x := by
  classical
  let F : ComplexTangent B V x →ₗ[ℂ] ComplexTangent B V x :=
    LinearMap.id - (h (B := B) (V := V) e x).comp (fiberDifferential P x)
  exact if hx : x ∈ e.source then
      F.codRestrict (complexVertical P x) (fun w => productRemainder_mem P he hx w)
    else 0

private theorem verticalRemainder_val
    (he : SmoothTrivialization (B := B) (V := V) P.f W e)
    {x : X} (hx : x ∈ e.source) (w : ComplexTangent B V x) :
    (verticalRemainder P he x w).val =
      w - h (B := B) (V := V) e x (fiberDifferential P x w) := by
  simp only [verticalRemainder, dif_pos hx] <;> rfl

/-- Smooth quotient descent in the actual quotient frames. A constant source
coordinate has a smooth local lift. The projection formula computes its
base component, and the inclusion formula recovers the vertical coordinates. -/
private theorem smoothVerticalDescent
    (he : SmoothTrivialization (B := B) (V := V) P.f W e)
    (ρ : (x : X) → complexVertical P x →ₗ[ℂ] P.T10 x)
    (r : (x : X) → QuotientFiber P x →ₗ[ℂ] P.T10 x)
    (hρ : ∀ (a : (y : X) → complexVertical P y) (x : X),
      SmoothComplexAt B V (fun y => (a y).val) x →
      SmoothComplexAt B V (fun y => (ρ y (a y)).val) x)
    (hr : ∀ (x : X) (w : ComplexTangent B V x),
      r x ((barred (P.T10 x)).mkQ w) = ρ x (verticalRemainder P he x w))
    (A C : QuotientCoordinates.Patch P) {x : X}
    (hx : x ∈ e.source) (ha : x ∈ A.dom) (hc : x ∈ C.dom) :
    JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.kMap y)).comp
      ((r y).comp (A.eMap y))) x := by
  apply jointAt_iff.mpr
  intro v
  obtain ⟨a, has, hclass⟩ := A.constantCoordinates ha v
  have hcut : SmoothComplexAt B V
      (fun y => (verticalRemainder P he y (a y)).val) x := by
    apply smoothFromGerm (smoothScaledAddAt (-1) (smoothLiftOnFrame P he A hx ha v.2) has)
    filter_upwards [e.open_source.mem_nhds hx, A.openDom.mem_nhds ha, hclass]
      with y hy hya hyq
    have hD : fiberDifferential P y (a y) = A.sMap y v.2 := by
      rw [← projection_class P y (a y), hyq]
      exact A.projection_formula hya v.1 v.2
    rw [verticalRemainder_val P he hy, hD, neg_one_smul, sub_eq_add_neg]
    exact add_comm _ _
  have hq : SmoothQuotientAt P
      (fun y => verticalInclusion P y (r y (A.eMap y v))) x := by
    refine ⟨fun y => (ρ y (verticalRemainder P he y (a y))).val,
      hρ (fun y => verticalRemainder P he y (a y)) x hcut, ?_⟩
    filter_upwards [hclass] with y hyq
    rw [← hyq, hr] <;> rfl
  have hd := (C.quotientSmooth_iff hc
    (fun y => verticalInclusion P y (r y (A.eMap y v)))).mp hq
  apply (smoothPair_iff.mp hd).1.congr_of_eventuallyEq
  filter_upwards [C.openDom.mem_nhds hc] with y hy
  let k := r y (A.eMap y v)
  let d := decode (C.kMap y) k
  have hk : C.kMap y d = k := apply_decode (C.kBij hy) k
  have hi : verticalInclusion P y k = C.eMap y (d, 0) :=
    (congrArg (verticalInclusion P y) hk.symm).trans (C.inclusion_formula hy d)
  change d = (decode (C.eMap y) (verticalInclusion P y k)).1
  rw [hi, decode_apply (C.eBij hy)]

/-- The first equivalence characterizes ρ as projection along the conjugate
vertical space. The neighborhoods supplied by patches_cover carry bijective
frames for both bundles. The section criterion expands chartD using the
differential at z of the fixed chart centered at y. Joint smoothness holds
in every pair of frames. The value on every class is the projected
vertical remainder, so it retracts the vertical inclusion and kills the
horizontal lift. -/
theorem verticalCoordinateOnQuotient
    (he : SmoothTrivialization (B := B) (V := V) P.f W e) :
    ∃ (ρ : (x : X) → complexVertical P x →ₗ[ℂ] P.T10 x)
      (r : (x : X) → QuotientFiber P x →ₗ[ℂ] P.T10 x),
      (∀ (x : X) (v : complexVertical P x) (k : P.T10 x),
        ρ x v = k ↔ v.val - k.val ∈ barred (P.T10 x)) ∧
      (∀ x ∈ e.source, ∃ A : QuotientCoordinates.Patch P,
        IsOpen (e.source ∩ A.dom) ∧ x ∈ e.source ∩ A.dom ∧
        ∀ y ∈ e.source ∩ A.dom,
          let D : (z : X) → RealT B V z →ₗ[ℝ] (B × V) := fun z =>
            (mfderiv 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) (chartAt (B × V) y) z).toLinearMap
          let smoothInChart : ((z : X) → ComplexTangent B V z) → Prop := fun a =>
            ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ (fun z => D z (vr (a z))) y ∧
            ContMDiffAt 𝓘(ℝ, B × V) 𝓘(ℝ, B × V) ∞ (fun z => D z (vi (a z))) y
          Function.Bijective (A.eMap y) ∧ Function.Bijective (A.kMap y) ∧
          (∀ i, smoothInChart (A.k i)) ∧
          (∀ s : (z : X) → QuotientFiber P z,
            (∃ a : (z : X) → ComplexTangent B V z, smoothInChart a ∧
              ∀ᶠ z in 𝓝 y, (barred (P.T10 z)).mkQ (a z) = s z) ↔
            SmoothValueAt 𝓘(ℝ, B × V) (fun z => decode (A.eMap z) (s z)) y) ∧
          JointAt 𝓘(ℝ, B × V) (fun z => (decode (A.kMap z)).comp
            ((r z).comp (A.eMap z))) y) ∧
      (∀ A C : QuotientCoordinates.Patch P, ∀ x ∈ e.source,
        x ∈ A.dom → x ∈ C.dom →
        JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.kMap y)).comp
          ((r y).comp (A.eMap y))) x) ∧
      ∀ (x : X) (hx : x ∈ e.source),
        (∀ w : ComplexTangent B V x,
          r x ((barred (P.T10 x)).mkQ w) =
            ρ x ⟨w - h (B := B) (V := V) e x (fiberDifferential P x w),
              productRemainder_mem P he hx w⟩) ∧
        (∀ k : P.T10 x, r x (verticalInclusion P x k) = k) ∧
        ∀ p : CVec B,
          r x ((barred (P.T10 x)).mkQ (h (B := B) (V := V) e x p)) = 0 := by
  classical
  obtain ⟨htypes, σ, hadd, _, ρ, hfst, hker, hsmooth⟩ :=
    smoothVerticalTypeProjection P
  have hbar (x : X) (a : ComplexTangent B V x) :
      a ∈ barred (P.T10 x) ↔ a ∈ antiholomorphicVertical P x := by
    have ht := (htypes x).2.2 (barV a)
    have hbb : barV (barV a) = a := by
      apply vec_ext
      · rfl
      · exact neg_neg (vi a)
    rw [hbb] at ht
    exact ht
  have hproj (x : X) (v : complexVertical P x) (k : P.T10 x) :
      ρ x v = k ↔ v.val - k.val ∈ barred (P.T10 x) := by
    let t : complexVertical P x := (σ x).symm (k, 0)
    have ht : t.val = k.val := (hadd x k 0).trans (add_zero k.val)
    have hpt : ρ x t = k := hfst x k 0
    calc
      ρ x v = k ↔ ρ x (v - t) = 0 := by
        rw [map_sub, hpt, sub_eq_zero]
      _ ↔ v - t ∈ (ρ x).ker := Iff.rfl
      _ ↔ v.val - k.val ∈ barred (P.T10 x) := by
        rw [hker x, hbar x (v.val - k.val), ← ht] <;> rfl
  have hkill (x : X) :
      barred (P.T10 x) ≤ ((ρ x).comp (verticalRemainder P he x)).ker := by
    intro b hb
    change ρ x (verticalRemainder P he x b) = 0
    by_cases hx : x ∈ e.source
    · have hle : antiholomorphicVertical P x ≤ complexVertical P x := by
        rw [← (htypes x).2.1]
        exact le_sup_right
      have hD : fiberDifferential P x b = 0 := hle ((hbar x b).mp hb)
      apply (hproj x (verticalRemainder P he x b) 0).mpr
      change (verticalRemainder P he x b).val - 0 ∈ barred (P.T10 x)
      simpa only [verticalRemainder_val P he hx, hD, map_zero, sub_zero] using hb
    · have h0 : verticalRemainder P he x = 0 := by
        simp only [verticalRemainder, dif_neg hx]
      rw [h0]
      exact map_zero (ρ x)
  let r : (x : X) → QuotientFiber P x →ₗ[ℂ] P.T10 x := fun x =>
    (barred (P.T10 x)).liftQ ((ρ x).comp (verticalRemainder P he x)) (hkill x)
  have hr (x : X) (w : ComplexTangent B V x) :
      r x ((barred (P.T10 x)).mkQ w) = ρ x (verticalRemainder P he x w) := rfl
  refine ⟨ρ, r, hproj, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨A, ha⟩ := QuotientCoordinates.patches_cover P x
    refine ⟨A, e.open_source.inter A.openDom, ⟨hx, ha⟩, ?_⟩
    intro y hy
    exact ⟨A.eBij hy.2, A.kBij hy.2, A.kSmooth y hy.2,
      A.quotientSmooth_iff hy.2,
      smoothVerticalDescent P he ρ r hsmooth hr A A hy.1 hy.2 hy.2⟩
  · intro A C x hx ha hc
    exact smoothVerticalDescent P he ρ r hsmooth hr A C hx ha hc
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · intro w
      rw [hr]
      apply congrArg (ρ x)
      exact Subtype.ext (verticalRemainder_val P he hx w)
    · intro k
      change r x ((barred (P.T10 x)).mkQ k.val) = k
      rw [hr]
      apply (hproj x _ k).mpr
      rw [verticalRemainder_val P he hx, vertical_zero P x k.val k.property,
        map_zero, sub_zero, sub_self]
      exact (barred (P.T10 x)).zero_mem
    · intro p
      rw [hr]
      have h0 : verticalRemainder P he x (h (B := B) (V := V) e x p) = 0 := by
        apply Subtype.ext
        rw [verticalRemainder_val P he hx, liftRightInverse P he hx, sub_self] <;> rfl
      rw [h0, map_zero]

end Trivialization
end ComplexFiberBundle.Geometry.ComplexBundles
end
