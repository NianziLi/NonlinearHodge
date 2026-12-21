import NonlinearBKNMorphism.Geometry.Correspondence.CartanDual
import NonlinearBKNMorphism.Geometry.Correspondence.MatrixCartan

/-!
# Descent of the Cartan projection to the path suspension

The displacement in a sheet is independent of the representative of
the compact reduction. A compact coefficient of a moving frame yields
the projection formula after applying the conjugation of its Lie algebra.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Global
open scoped Manifold Topology ContDiff

variable {G E Y V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    [MulAction G Y] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G Y]

theorem action_adjoint (g : G) (y : Y) (a : E) :
    fundamental G E V (g • y) (adjoint E g a) =
      D V V (fun z : Y => g • z) y (fundamental G E V y a) := by
  let m := fun r : G => r⁻¹ • (g • y)
  let n := fun k : G => k⁻¹ • y
  let u := fun z : Y => g • z
  have hj := (conjugate_smooth (E := E) g).mdifferentiable (by simp) 1
  have hm := (smooth_inverse_orbit (K := G) (L := E) (E := V) (g • y)).mdifferentiable (by simp)
  have hn := (smooth_inverse_orbit (K := G) (L := E) (E := V) y).mdifferentiable (by simp)
  have hc : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (fun _ : Y => g) := contMDiff_const
  have hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ u := hc.smul contMDiff_id
  have he : m ∘ conjugate g = u ∘ n := by
    funext k
    change (g * k * g⁻¹)⁻¹ • (g • y) = g • (k⁻¹ • y)
    simp only [mul_inv_rev,inv_inv,mul_smul,inv_smul_smul]
  have hd := mfderiv_comp 1 (f := conjugate g) (g := m) (hm _) hj
  rw [he,mfderiv_comp 1 (f := n) (g := u) (hs.mdifferentiable (by simp) _) (hn _)] at hd
  have hv : D E V m (conjugate g 1) (D E E (conjugate g) 1 a) = D V V u (n 1) (D E V n 1 a) :=
    DFunLike.congr_fun hd.symm a
  rw [map_one,show n 1 = y by simp [n]] at hv
  exact hv

end NonlinearBKNMorphism.Coupling.Associated

open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

@[instance_reducible] private def reductionCartanQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance reductionCartanAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  reductionCartanQuotient _

set_option maxHeartbeats 1200000

open Filter Global Hamiltonian FiberFrame Sections

variable [Nonempty L.Y.carrier]

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

variable (h : SuspendedMetric.Kahler L.Y form)

variable (c : Chart.Cover R.associated)

local notation "H₀" => R.connection h c

local notation "D₀" => realConnection L

open GeometricData Axes

open PrincipalEquations LocalField
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle

variable (hc : R.CartanCharts h c)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [LieGroup 𝓘(ℂ,E) ∞ L.G.Points]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]

variable [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

omit [Nonempty L.Y.carrier] [FiniteDimensional ℂ E]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)] [FiniteDimensional ℝ Z]
    [LieGroup 𝓘(ℂ,E) ∞ L.G.Points] [IsTopologicalGroup (stabilizer L form)]
    [CompactSpace (stabilizer L form)] [MeasurableSpace (stabilizer L form)]
    [BorelSpace (stabilizer L form)] [ContinuousSMul (stabilizer L form) L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier] in
theorem compactAdjoint_apply
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (g : G) (a : Z) :
    compactAdjoint (form := form) g a (E := E) =
      adjoint E g (D Z E (stabilizer L form).subtype 1 a) := by
  have hd := mfderiv_comp 1 (f := (stabilizer L form).subtype) (g := conjugate g)
    ((conjugate_smooth (E := E) g).mdifferentiable (by simp) _) hi
  exact DFunLike.congr_fun hd a

omit [LieGroup 𝓘(ℂ,E) ∞ L.G.Points] in
theorem flatForm_frame
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (horb : ∀ y : Y, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y))
    (x : X) (s a : B) (g : G)
    (hg : g • form = HarmonicReduction.family form H (slicePath L x s)) :
    ∃ b : Z, R.flatForm h c hc x s a (E := E) =
      -(Complex.I • compactAdjoint (form := form) g b) := by
  let p := slicePath L x s
  let fr : FrameAt L form H (endpoint p) := ⟨p,rfl,g,hg⟩
  let u := axisMap (K := K) ((bundleP).f x) (endpoint p) a
  refine ⟨R.generator h c hc fr u,?_⟩
  change R.displacement h c hc (sliceFrame L form H x s) u (E := E) =
    R.displacement h c hc fr u (E := E)
  apply fundamental_injective (E := E) («V» := V) (faithful_action L)
  funext y
  apply (dev).vf_injective p y
  apply Subtype.ext
  exact (R.displacement_apply h c hc hi horb (sliceFrame L form H x s) u y).symm.trans
    (R.displacement_apply h c hc hi horb fr u y)

theorem cartan_formula
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (horb : ∀ y : Y, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y))
    (hr : CompactConjugation (LinearMap.range (D Z E (stabilizer L form).subtype 1).toLinearMap))
    (x : X) (s a : B) (g : B → G)
    (hg : g s • form = HarmonicReduction.family form H (slicePath L x s))
    (k : Z)
    (hk : R.flatForm h c hc x s a (E := E) =
      compactAdjoint (form := form) (g s) k - adjoint E (g s) (gaugeForm E g s a)) :
    (2 : ℕ) • R.flatForm h c hc x s a (E := E) = dualForm hr.realLinear g s a := by
  obtain ⟨b,hb⟩ := R.flatForm_frame h c hc hi horb x s a (g s) hg
  let j := D Z E (stabilizer L form).subtype 1
  let w := gaugeForm E g s a
  rw [compactAdjoint_apply hi,← adjoint_complex_smul,← map_neg] at hb
  rw [compactAdjoint_apply hi,← map_sub] at hk
  have hi' : Function.Injective (adjoint E (g s)) := (complexAdjoint_bijective (E := E) (g s)).1
  have he : j k - w = -(Complex.I • j b) := hi' (hk.symm.trans hb)
  have ha : hr.realLinear (j k - w) = -(j k - w) := by
    rw [he,map_neg,hr.apply_I,show hr.realLinear (j b) = j b from hr.fixed ⟨b,rfl⟩]
  rw [map_sub,show hr.realLinear (j k) = j k from hr.fixed ⟨k,rfl⟩] at ha
  have hd : (2 : ℕ) • (j k - w) = hr.realLinear w - w := by
    rw [two_smul]
    calc
      _ = - (j k - hr.realLinear w) + (j k - w) := by rw [ha,neg_neg]
      _ = _ := by abel
  rw [hk,← map_nsmul]
  exact congrArg (adjoint E (g s)) hd

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
