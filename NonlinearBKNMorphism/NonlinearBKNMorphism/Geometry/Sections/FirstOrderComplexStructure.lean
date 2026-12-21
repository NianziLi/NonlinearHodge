import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import NonlinearBKNMorphism.Geometry.Sections.FirstOrderHiggs

/-!
# Cauchy–Riemann equation for sections

Li–Sheng, Remark 2.6. We reconstruct the almost complex structure from
the inverse image of the Dolbeault splitting, so the test on the real
differential uses the given operator, not an independent choice of J.
-/

noncomputable section

namespace NonlinearBKNMorphism.Sections

open TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

set_option maxHeartbeats 900000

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
  (P : ComplexFiberBundleOver B V X S Y)
  (u : SmoothSection B V P.f)

open ComplexFiberBundle.Geometry.DolbeaultOperators

variable (D : QuotientDbar P)

/-- Every real tangent vector is the first component of a vector in the
antiholomorphic plane. The correction from a quotient representative
lies in the antiholomorphic vertical graph. -/
theorem antiPlane_exists (x : X) (r : RealT B V x) :
    ∃ t : RealT B V x, vec r t ∈ antiPlane P D x := by
  let df := bundleD (B := B) (V := V) P.f x
  let a : antiSpace B := ⟨incl01 (df r), df r, rfl⟩
  obtain ⟨v, hv⟩ := (P.T01 x).mkQ_surjective (dbarLift P D x a)
  have he : cMap df v = a.val := by
    rw [← dbarLift_right P D x a, ← hv]
    rfl
  have hr : df (vr v) = df r := congrArg vr he
  let k : verticalSpace B V P.f x := ⟨r - vr v, by
    change df (r - vr v) = 0
    rw [map_sub, hr, sub_self]⟩
  let z := vec k.val (P.J x k).val
  have hz : z ∈ P.T01 x := ⟨k, rfl⟩
  have e : z + v = vec r ((P.J x k).val + vi v) :=
    vec_ext (sub_add_cancel r (vr v)) rfl
  refine ⟨(P.J x k).val + vi v, a, ?_⟩
  rw [← e, ← hv]
  apply (quotient_eq_iff _ _ _).mpr
  rw [show v - (z + v) = -z by abel]
  exact (P.T01 x).neg_mem hz

/-- No nonzero purely imaginary vector belongs to the (0,1) graph. -/
theorem antiPlane_imaginary (x : X) (t : RealT B V x)
    (h : vec 0 t ∈ antiPlane P D x) : t = 0 := by
  obtain ⟨a, ha⟩ := h
  have hr : a.val = cMap (bundleD (B := B) (V := V) P.f x) (vec 0 t) := by
    rw [← dbarLift_right P D x a, ha]
    rfl
  have h0 : a = 0 := by
    obtain ⟨b, hb⟩ := a.property
    have hb0 : b = 0 := by
      have e := congrArg vr (hb.trans hr)
      exact e.trans (map_zero (bundleD (B := B) (V := V) P.f x))
    apply Subtype.ext
    change vec b (Complex.I • b) = a.val at hb
    rw [← hb, hb0, smul_zero]
    rfl
  rw [h0, map_zero] at ha
  obtain ⟨k, hk⟩ := (quotientZero_iff P x _).mp ha.symm
  have hk0 : k = 0 := Subtype.ext (congrArg vr hk.symm)
  rw [hk0, map_zero] at hk
  exact congrArg vi hk

theorem antiPlane_unique (x : X) (r t w : RealT B V x)
    (ht : vec r t ∈ antiPlane P D x) (hw : vec r w ∈ antiPlane P D x) : t = w := by
  have h := (antiPlane P D x).sub_mem ht hw
  rw [show vec r t - vec r w = vec 0 (t - w) from vec_ext (sub_self r) rfl] at h
  exact sub_eq_zero.mp (antiPlane_imaginary P D x _ h)

/-- The real endomorphism with the specified antiholomorphic graph. -/
def inducedJ (x : X) : RealT B V x →ₗ[ℝ] RealT B V x where
  toFun r := Classical.choose (antiPlane_exists P D x r)
  map_add' r t := antiPlane_unique P D x _ _ _
    (Classical.choose_spec (antiPlane_exists P D x (r + t)))
    ((antiPlane P D x).add_mem (Classical.choose_spec (antiPlane_exists P D x r))
      (Classical.choose_spec (antiPlane_exists P D x t)))
  map_smul' a r := by
    have h := (antiPlane P D x).smul_mem (a : ℂ)
      (Classical.choose_spec (antiPlane_exists P D x r))
    have e (t : RealT B V x) : (a : ℂ) • vec r t = vec (a • r) (a • t) := by
      apply vec_ext <;> simp only [vr_smul, vi_smul, Complex.ofReal_re, Complex.ofReal_im,
        vr_vec, vi_vec, zero_smul, add_zero, sub_zero]
    rw [e] at h
    exact antiPlane_unique P D x _ _ _
      (Classical.choose_spec (antiPlane_exists P D x (a • r))) h

theorem mem_antiPlane_iff (x : X) (r t : RealT B V x) :
    vec r t ∈ antiPlane P D x ↔ t = inducedJ P D x r := by
  have h : vec r (inducedJ P D x r) ∈ antiPlane P D x :=
    Classical.choose_spec (antiPlane_exists P D x r)
  exact ⟨fun ht => antiPlane_unique P D x r _ _ ht h, fun e => e.symm ▸ h⟩

theorem inducedJ_square (x : X) (r : RealT B V x) :
    inducedJ P D x (inducedJ P D x r) = -r := by
  have h := (antiPlane P D x).smul_mem Complex.I
    ((mem_antiPlane_iff P D x r _).mpr rfl)
  rw [(vecCoordinateLaws _ _).2.2, mem_antiPlane_iff, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

theorem inducedJ_vertical (x : X) (k : verticalSpace B V P.f x) :
    inducedJ P D x k.val = (P.J x k).val := by
  symm
  apply (mem_antiPlane_iff _ _ _ _ _).mp
  refine ⟨0, ?_⟩
  rw [map_zero]
  exact ((quotientZero_iff P x _).mpr ⟨k, rfl⟩).symm

theorem inducedJ_projects (x : X) (r : RealT B V x) :
    bundleD (B := B) (V := V) P.f x (inducedJ P D x r) =
      Complex.I • bundleD (B := B) (V := V) P.f x r := by
  obtain ⟨a, ha⟩ := (mem_antiPlane_iff P D x r _).mpr rfl
  have he : cMap (bundleD (B := B) (V := V) P.f x) (vec r (inducedJ P D x r)) = a.val := by
    rw [← dbarLift_right P D x a, ha]
    rfl
  obtain ⟨b, hb⟩ := a.property
  have h := he.trans hb.symm
  exact (congrArg vi h).trans (congrArg (Complex.I • ·) (congrArg vr h).symm)

/-- Remark 2.6, without any assumption of integrability. -/
theorem dbar_zero_iff_commutes :
    (∀ s, dbar P u D s = 0) ↔
      ∀ s b, du u s (Complex.I • b) = inducedJ P D (u.map s) (du u s b) := by
  rw [dbar_zero_iff]
  constructor
  · intro h s b
    exact (mem_antiPlane_iff P D _ _ _).mp (h s ⟨incl01 b, b, rfl⟩)
  · intro h s a
    obtain ⟨b, hb⟩ := a.property
    rw [← hb]
    exact (mem_antiPlane_iff P D _ _ _).mpr (h s b)

section Integrated

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

/-- The complex chart atlas on X realizes the operator D if its chart
complex structure is the one recovered from D. -/
def RealizesDbar : Prop :=
  ∀ (x : X) (v : B × V), inducedJ P D x v = Complex.I • v

private theorem holomorphic_iff_linear (s : S) :
    MDifferentiableAt 𝓘(ℂ, B) 𝓘(ℂ, B × V) u.map s ↔
      ∀ b : B, du u s (Complex.I • b) = Complex.I • (show B × V from du u s b) := by
  let p := chartAt B s s
  let w : B → B × V := fun t => chartAt (B × V) (u.map s) (u.map ((chartAt B s).symm t))
  have hr := (u.smooth s).mdifferentiableAt (by simp)
  have hw : DifferentiableWithinAt ℝ w (Set.range (id : B → B)) p :=
    hr.differentiableWithinAt_writtenInExtChartAt
  rw [Set.range_id, differentiableWithinAt_univ] at hw
  have hd (b : B) : du u s b = fderiv ℝ w p b := by
    have ht : (show B →L[ℝ] B × V from mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B × V) u.map s) =
        fderiv ℝ w p := by
      unfold mfderiv
      rw [ite_eq_left hr]
      change fderivWithin ℝ w (Set.range (id : B → B)) p = _
      rw [Set.range_id, fderivWithin_univ]
    exact DFunLike.congr_fun ht b
  constructor
  · intro h b
    have hc : DifferentiableWithinAt ℂ w (Set.range (id : B → B)) p :=
      h.differentiableWithinAt_writtenInExtChartAt
    rw [Set.range_id, differentiableWithinAt_univ] at hc
    have eq : fderiv ℝ w p = (fderiv ℂ w p).restrictScalars ℝ :=
      (hc.hasFDerivAt.restrictScalars ℝ).fderiv
    exact (hd (Complex.I • b)).trans (by
      change fderiv ℝ w p (Complex.I • b) = Complex.I • (show B × V from du u s b)
      have hb : (show B × V from du u s b) = fderiv ℝ w p b := hd b
      rw [hb, eq]
      exact map_smul (fderiv ℂ w p) Complex.I b)
  · intro h
    apply NonlinearHodge.PaperGeometry.mdifferentiableAt_of_complex_realChartDerivative
      hr.continuousAt hw
    intro b
    exact (hd (Complex.I • b)).symm.trans
      ((h b).trans (congrArg (fun v : B × V => Complex.I • v) (hd b)))

/-- Remark 2.6, integrable case, in the given complex charts on X.
The chart realization is separate from the involutivity criterion. -/
theorem dbar_zero_iff_holomorphic (hD : RealizesDbar P D) :
    (∀ s, dbar P u D s = 0) ↔ MDifferentiable 𝓘(ℂ, B) 𝓘(ℂ, B × V) u.map := by
  rw [dbar_zero_iff_commutes]
  apply forall_congr'
  intro s
  rw [holomorphic_iff_linear P u s]
  apply forall_congr'
  intro b
  exact iff_of_eq (congrArg (fun v : RealT B V (u.map s) => du u s (Complex.I • b) = v)
    (hD (u.map s) (du u s b)))

end Integrated
end NonlinearBKNMorphism.Sections
