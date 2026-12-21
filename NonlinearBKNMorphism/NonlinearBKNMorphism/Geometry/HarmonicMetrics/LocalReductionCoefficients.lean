import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactFormComparison
import Mathlib.Tactic.Module

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open scoped Topology Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics

universe u

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable (G : ComplexManifold.{u}) [Group G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    (K : Subgroup G.carrier) (X : Submodule ℝ G.model) [ChartedSpace X K]
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient of the flat connection in the smooth frame a.
The left translation is fixed at the evaluation point x. -/
def localA (a : E → G.carrier) (x : E) : E →L[ℝ] G.model :=
  fderiv ℝ (fun z => chartAt G.model (1 : G.carrier) ((a x)⁻¹ * a z)) x

/-- The holomorphic adjoint action in the identity chart, including for
group elements that need not lie in that chart. -/
def localAd (g : G.carrier) : G.model →L[ℂ] G.model :=
  fderiv ℂ (coordMap G.model G.model (conjugateBy g)) (unitCoord G.model G.carrier)

variable [FiniteDimensional ℂ G.model]

/-- The complexified differential of the compact inclusion. -/
def realSplit (hsplit : Function.Bijective (fun z : X × X =>
    differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2)) : (X × X) ≃L[ℝ] G.model := by
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  exact (LinearEquiv.ofBijective
    (show X × X →ₗ[ℝ] G.model from
      { toFun := fun z => differential X G.model K.subtype z.1 +
          Complex.I • differential X G.model K.subtype z.2
        map_add' := by
          intro z w
          simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
          abel
        map_smul' := by
          intro r z
          simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add]
          rw [smul_comm Complex.I r] }) hsplit).toContinuousLinearEquiv

theorem realSplit_apply (x y : X) :
    realSplit G K X hsplit (x,y) = differential X G.model K.subtype x +
      Complex.I • differential X G.model K.subtype y := rfl

/-- Projection to the real Lie algebra of the compact stabilizer. -/
def compactProjection : G.model →L[ℝ] G.model :=
  (differential X G.model K.subtype).comp
    ((ContinuousLinearMap.fst ℝ X X).comp (realSplit G K X hsplit).symm.toContinuousLinearMap)

/-- Projection to the imaginary summand in the compact real form. -/
def imaginaryProjection : G.model →L[ℝ] G.model :=
  Complex.I • ((differential X G.model K.subtype).comp
    ((ContinuousLinearMap.snd ℝ X X).comp (realSplit G K X hsplit).symm.toContinuousLinearMap))

def localAK (a : E → G.carrier) (x : E) : E →L[ℝ] G.model :=
  (compactProjection G K X hsplit).comp (localA G a x)

def localPsi (a : E → G.carrier) (x : E) : E →L[ℝ] G.model :=
  (imaginaryProjection G K X hsplit).comp (localA G a x)

/-- Write the self-adjoint part of the flat connection back in the flat
frame by applying Ad(a). -/
def localAlpha (a : E → G.carrier) (x : E) : E →L[ℝ] G.model :=
  ((localAd G (a x)).restrictScalars ℝ).comp (localPsi G K X hsplit a x)

theorem localAK_apply (a : E → G.carrier) (x v : E) :
    localAK G K X hsplit a x v = differential X G.model K.subtype
      ((realSplit G K X hsplit).symm (localA G a x v)).1 := rfl

theorem localPsi_apply (a : E → G.carrier) (x v : E) :
    localPsi G K X hsplit a x v = Complex.I • differential X G.model K.subtype
      ((realSplit G K X hsplit).symm (localA G a x v)).2 := rfl

theorem localAlpha_apply (a : E → G.carrier) (x v : E) :
    localAlpha G K X hsplit a x v =
      localAd G (a x) (localPsi G K X hsplit a x v) := rfl

theorem compact_add_imaginary (v : G.model) :
    compactProjection G K X hsplit v + imaginaryProjection G K X hsplit v = v :=
  (realSplit G K X hsplit).apply_symm_apply v

theorem localA_split (a : E → G.carrier) (x : E) :
    localAK G K X hsplit a x + localPsi G K X hsplit a x = localA G a x := by
  ext v
  exact compact_add_imaginary G K X hsplit (localA G a x v)

end ComplexFiberBundle.Geometry.HarmonicMetrics
end
