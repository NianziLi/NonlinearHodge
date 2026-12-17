import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczKernel

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {om : Forms n Y}


open private poissonContinuous_zero from
  ComplexFiberBundle.Geometry.Mabuchi.WeakPoissonForDivergence

namespace RealGradient

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  (ho : Kahler om)

omit [CompactSpace Y] [T2Space Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem potential_of_scalar (u : Scalar n Y) : SmoothPotential (n := n) u.val :=
  ⟨u.property.1,fun c x hx => (u.property.2 c x hx).contDiffWithinAt⟩

def gradOf (u : Scalar n Y) : RealGradient om u.val :=
  (exists_grad ho (potential_of_scalar u)).some

def applyOp (u : Scalar n Y) : Scalar n Y :=
  let h := (gradOf ho u).op_smooth ho
  ⟨(gradOf ho u).op,h.1,fun c _ hx => (h.2 c).contDiffAt (c.openDom.mem_nhds hx)⟩

def testPair (u : Scalar n Y) : Scalar n Y →ₗ[ℝ] ℝ where
  toFun v := ∫ y, u.val y * v.val y ∂kahlerVolume om
  map_add' v w := by
    change (∫ y, u.val y * (v.val y + w.val y) ∂kahlerVolume om) = _
    simp_rw [mul_add]
    exact integral_add (poissonIntegrable ho (u.property.1.mul v.property.1))
      (poissonIntegrable ho (u.property.1.mul w.property.1))
  map_smul' a v := by
    change (∫ y, u.val y * (a * v.val y) ∂kahlerVolume om) =
      a * ∫ y, u.val y * v.val y ∂kahlerVolume om
    rw [← integral_const_mul]
    simp_rw [mul_left_comm a]

theorem testPair_comm (u v : Scalar n Y) : testPair ho u v = testPair ho v u := by
  change (∫ y, u.val y * v.val y ∂kahlerVolume om) =
    ∫ y, v.val y * u.val y ∂kahlerVolume om
  simp_rw [mul_comm (u.val _)]

theorem testPair_zero (u : Scalar n Y) (h : testPair ho u u = 0) : u = 0 := by
  have hz := poissonContinuous_zero ho (f := fun y => u.val y * u.val y)
    (u.property.1.mul u.property.1) (fun _ => mul_self_nonneg _) h
  exact Subtype.ext (funext fun y => mul_self_eq_zero.mp (hz y))

theorem testPair_ext {u v : Scalar n Y} (he : ∀ z, testPair ho z u = testPair ho z v) :
    u = v := by
  apply sub_eq_zero.mp
  apply testPair_zero ho
  rw [map_sub,he,sub_self]

theorem testPair_adjoint (u v : Scalar n Y) :
    testPair ho v (applyOp ho u) = testPair ho (applyOp ho v) u := by
  rw [testPair_comm _ (applyOp ho v)]
  exact (gradOf ho u).op_symmetric ho (gradOf ho v)

/-- The scalar linearization with the positive sign and the factor
corresponding to twice the complex Hessian. Linearity follows by
testing against arbitrary smooth functions. -/
def lich : Scalar n Y →ₗ[ℝ] Scalar n Y where
  toFun := applyOp ho
  map_add' u v := by
    apply testPair_ext ho
    intro z
    rw [map_add,testPair_adjoint,testPair_adjoint,testPair_adjoint,map_add]
  map_smul' a u := by
    apply testPair_ext ho
    intro z
    rw [map_smul,testPair_adjoint,testPair_adjoint,map_smul]
    rfl

theorem scalar_linearization
    (hc : ∀ c, ∀ x ∈ c.dom, ∀ y ∈ c.dom, scalar (om c) x = scalar (om c) y)
    (u : Scalar n Y) {η : ℝ → Forms n Y} {t : ℝ} (ht : η t = om)
    (hs : ∀ c, ∀ x ∈ c.dom, ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => η q.1 c q.2) (t,x))
    (hd : ∀ c, ∀ x ∈ c.dom, ∀ v w,
      HasDerivAt (fun s => η s c x v w) (2 * ddc u.val c x v w) t)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    HasDerivAt (fun s => scalar (η s c) x) (-(lich ho u).val (c.param x)) t :=
  (gradOf ho u).scalar_deriv ho hc ht hs hd c x hx

/-- Symmetry, nonnegativity and the full smooth annihilator of the
range. The last equivalence is asserted on smooth scalars only. -/
theorem smooth_lichnerowicz (u : Scalar n Y) :
    (∫ y, (lich ho u).val y ∂kahlerVolume om) = 0 ∧
    (∀ v, testPair ho v (lich ho u) = testPair ho (lich ho v) u) ∧
    0 ≤ testPair ho u (lich ho u) ∧
    (testPair ho u (lich ho u) = 0 ↔ lich ho u = 0) ∧
    (lich ho u = 0 ↔ ∀ c, ContDiffOn ℂ ∞ ((gradOf ho u).W c) c.dom) ∧
    ((∀ v, testPair ho u (lich ho v) = 0) ↔ lich ho u = 0) := by
  let G := gradOf ho u
  have hz : lich ho u = 0 ↔ G.op = 0 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have he : testPair ho u (lich ho u) = 0 ↔ lich ho u = 0 :=
    (G.energy_zero_iff ho).trans hz.symm
  refine ⟨G.op_mean_zero ho,testPair_adjoint ho u,G.nonnegative ho,he,
    hz.trans (G.kernel ho),fun h => he.mp (h u),?_⟩
  intro h v
  have ha : testPair ho u (lich ho v) = testPair ho (lich ho u) v :=
    testPair_adjoint ho v u
  rw [ha,testPair_comm _ (lich ho u),h,map_zero]

end RealGradient
end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
