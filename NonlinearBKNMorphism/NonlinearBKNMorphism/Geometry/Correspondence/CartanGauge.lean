import NonlinearBKNMorphism.Geometry.Correspondence.PrincipalFlatGauge
import NonlinearBKNMorphism.Geometry.Correspondence.CartanCharts

/-!
# The Lie algebra form of a reduction in a flat gauge

Read the rotated displacement in a fixed compact frame over a point.
The infinitesimal generator is recovered by a linear section of the
action onto its image. Conjugation by the representative of the frame
and multiplication by −i recover the full Lie algebra valued form in
the flat frame, independently of any kernel of the infinitesimal action.
-/

noncomputable section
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

@[instance_reducible] private def gaugeQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance gaugeAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  gaugeQuotient _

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

/-- The interface only requires a linear right inverse on the image.
This applies to actions with infinitesimal stabilizers. -/
private theorem lift_range {U W T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup T] [Module ℝ T]
    (g : W →ₗ[ℝ] T) (f : U →ₗ[ℝ] T) (hm : ∀ u, f u ∈ LinearMap.range g) :
    ∃ b : U →ₗ[ℝ] W, ∀ u, f u = g (b u) := by
  obtain ⟨k,hk⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  let u := f.codRestrict _ hm
  refine ⟨k.comp u,?_⟩
  intro a
  exact congrArg Subtype.val (DFunLike.congr_fun hk (u a)).symm

theorem generator_exists (hc : R.CartanCharts h c) {s : S} (fr : FrameAt L form H s) :
    ∃ b : B →ₗ[ℝ] Z, ∀ a : B, ∀ y : Y, let x := fr.eval y
      ((inducedJ (bundleP) H₀).J x ((H₀).lift x a - (D₀).lift x a) : A) =
      ((fr.deriv y (fundamental K₀ Z V y (b a))).val : A) := by
  let M : B →ₗ[ℝ] ({x : X // (bundleP).f x = s} → A) :=
    { toFun := fun a x => (inducedJ (bundleP) H₀).J x.val
        ((H₀).lift x.val a - (D₀).lift x.val a)
      map_add' := by
        intro a b
        funext x
        rw [map_add,map_add,add_sub_add_comm,map_add]
        rfl
      map_smul' := by
        intro r a
        funext x
        rw [map_smul,map_smul,← smul_sub,map_smul]
        rfl }
  let T := fr.verticalFrame.field (K := K₀) (L := Z)
  have hm (a : B) : M a ∈ LinearMap.range T := by
    obtain ⟨b,hb⟩ := (R.along_iff h fr _).mp (hc.rotated _ _ _ s a)
    refine ⟨b,?_⟩
    funext z
    obtain ⟨y,rfl⟩ := fr.equiv.surjective z
    exact (fr.verticalFrame.field_eval (K := K₀) b y).trans (hb y).symm
  obtain ⟨b,hb⟩ := lift_range T M hm
  refine ⟨b,?_⟩
  intro a y
  exact (congrFun (hb a) (fr.equiv y)).trans (fr.verticalFrame.field_eval (K := K₀) _ y)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace L.G.Points] [ChartedSpace E L.G.Points]
    [LieGroup 𝓘(ℝ,E) ∞ L.G.Points] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,L.Y.model) ∞ L.G.Points L.Y.carrier]
    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

def compactAdjoint (g : G) : Z →L[ℝ] E :=
  D Z E (fun k : K₀ => g * k.val * g⁻¹) 1

omit [IsTopologicalGroup (stabilizer L form)] [Nonempty L.Y.carrier]
    [CompactSpace (stabilizer L form)] [MeasurableSpace (stabilizer L form)]
    [BorelSpace (stabilizer L form)] [ContinuousSMul (stabilizer L form) L.Y.carrier]
    [FiniteDimensional ℝ Z] in
theorem adjoint_fundamental
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (g : G) (y : Y) (a : Z) :
    fundamental G E V (g • y) (compactAdjoint (form := form) g a) =
      D V V (fun z : Y => g • z) y (fundamental K₀ Z V y a) := by
  let j := fun k : K₀ => g * k.val * g⁻¹
  let m := fun r : G => r⁻¹ • (g • y)
  let n := fun k : K₀ => k⁻¹ • y
  let u := fun z : Y => g • z
  have hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun k : G => g * k * g⁻¹) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hj : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) j 1 :=
    (hk.mdifferentiable (by simp) _).comp _ hi
  have hm := (smooth_inverse_orbit (K := G) (L := E) (E := V) (g • y)).mdifferentiable (by simp)
  have hn := (smooth_inverse_orbit (K := K₀) (L := Z) (E := V) y).mdifferentiable (by simp)
  have hu := (real_smooth (actionHol L g)).mdifferentiable (by simp)
  have he : m ∘ j = u ∘ n := by
    funext k
    change (g * k.val * g⁻¹)⁻¹ • (g • y) = g • (k.val⁻¹ • y)
    simp only [mul_inv_rev,inv_inv,mul_smul,inv_smul_smul]
  have hd := mfderiv_comp 1 (f := j) (g := m) (hm _) hj
  rw [he,mfderiv_comp 1 (f := n) (g := u) (hu _) (hn _)] at hd
  have hv : D E V m (j 1) (D Z E j 1 a) = D V V u (n 1) (D Z V n 1 a) :=
    DFunLike.congr_fun hd.symm a
  rw [show j 1 = 1 by simp [j],show n 1 = y by simp [n]] at hv
  exact hv

variable (hc : R.CartanCharts h c)

/-- The real generator takes values in the Lie algebra of the compact
group, with the kernel of its action quotiented out by linear lifting. -/
def generator {s : S} (fr : FrameAt L form H s) : B →ₗ[ℝ] Z :=
  (R.generator_exists h c hc fr).choose

/-- The principal form in the flat frame at a representative. -/
def displacement {s : S} (fr : FrameAt L form H s) : B →ₗ[ℝ] E where
  toFun a := -(Complex.I • compactAdjoint (form := form) fr.g (R.generator h c hc fr a))
  map_add' a b := by rw [map_add,map_add,smul_add,neg_add]
  map_smul' r a := by
    rw [map_smul,map_smul,smul_comm Complex.I r,smul_neg]
    rfl

theorem displacement_apply
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (horb : ∀ y : Y, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y))
    {s : S} (fr : FrameAt L form H s) (a : B) (y : Y) :
    let x := (atlas K).point L fr.p y
    ((H₀).lift x a : A) - ((D₀).lift x a : A) =
      (((dev).vf fr.p y (fundamental G E V y (R.displacement h c hc fr (E := E) a))).val : A) := by
  have hy : Function.Surjective (fun z : Y => fr.g • z) :=
    fun z => ⟨fr.g⁻¹ • z,smul_inv_smul _ _⟩
  obtain ⟨v,rfl⟩ := hy y
  let x := fr.eval v
  let b := R.generator h c hc fr a
  let u := fundamental K₀ Z V v b
  let J := (inducedJ (bundleP) H₀).J x
  have hd : J ((H₀).lift x a - (D₀).lift x a) = (fr.deriv v u).val :=
    (R.generator_exists h c hc fr).choose_spec a v
  have hh : ((H₀).lift x a : A) - ((D₀).lift x a : A) =
      ((fr.deriv v (-(Complex.I • u))).val : A) := by
    have he := congrArg J hd
    unfold J at he
    rw [(inducedJ (bundleP) H₀).square,(inducedJ (bundleP) H₀).vertical,
      ← fr.deriv_complex] at he
    rw [map_neg,Submodule.coe_neg]
    exact neg_eq_iff_eq_neg.mp he
  have h₁ := (Suspension.complex_iff (1 : G)
    ((smooth_inverse_orbit (K := G) (L := E) (E := V) (fr.g • v)).mdifferentiable
      (by simp) 1)).mp (horb _ 1) (compactAdjoint (form := form) fr.g b)
  have h₂ := (Suspension.complex_iff v
    ((real_smooth (actionHol L fr.g) v).mdifferentiableAt (by simp))).mp (actionHol L fr.g v) u
  let j := D V V (fun z : Y => fr.g • z) v
  have ee : fundamental G E V (fr.g • v) (R.displacement h c hc fr (E := E) a) =
      j (-(Complex.I • u)) := by
    change fundamental G E V (fr.g • v) (-(Complex.I • compactAdjoint (form := form) fr.g b)) = _
    have h₃ : fundamental G E V (fr.g • v) (Complex.I • compactAdjoint (form := form) fr.g b) =
        Complex.I • fundamental G E V (fr.g • v) (compactAdjoint (form := form) fr.g b) := h₁
    rw [map_neg,h₃,adjoint_fundamental hi,map_neg]
    exact congrArg Neg.neg h₂.symm
  rw [ee]
  exact hh

/-- The only rescaling of the base directions is that dictated by
the differential of the original chart. -/
def axisMap (r s : S) : B →ₗ[ℝ] B where
  toFun a := baseAxis r (axisCoord r a) s
  map_add' a b := by simp only [baseAxis,axisCoord,map_add]
  map_smul' r a := by simp only [baseAxis,axisCoord,map_smul,RingHom.id_apply]

def flatForm (x : X) (s : B) : B →ₗ[ℝ] E :=
  (R.displacement h c hc (sliceFrame L form H x s)).comp
    (axisMap (K := K) ((bundleP).f x) (endpoint (slicePath L x s)))

theorem in_flat_frame
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (horb : ∀ y : Y, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y))
    (x : X) :
    InFlatFrame L H₀ x (R.flatForm h c hc x (E := E)) := by
  intro s _ y a
  exact R.displacement_apply h c hc hi horb (sliceFrame L form H x s)
    (baseAxis ((bundleP).f x) (axisCoord ((bundleP).f x) a) (endpoint (slicePath L x s))) y

variable [FiniteDimensional ℂ E]

/-- A condition purely on the Lie algebra valued one-form of the
given reduction. It is independent of fiber coordinates. -/
def PrincipalHiggs (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ChartedSpace E L.G.Points] : Prop :=
  ∀ x : X, ∀ s, s ∈ (fun b => Axes.origin L x + b) ⁻¹' ((baseChart L x).target ∩
    (baseChart L x).symm ⁻¹' (atlas K).sheet (Axes.path L x)) →
      PrincipalEquations.At (commutator G) (R.flatForm h c hc x (E := E)) s

/-- Construct the nonlinear splitting of a path suspension from the
principal compact reduction and its Lie algebra equations. -/
def splittingOfPrincipal
    (hi : MDifferentiableAt 𝓘(ℝ,Z) 𝓘(ℝ,E) (fun k : K₀ => k.val) 1)
    (horb : ∀ y : Y, MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,V) (fun g : G => g⁻¹ • y))
    (hh : R.PrincipalHiggs h c hc E) : Splitting.{u,u} L :=
  R.splittingOfReduction h c (hc.principal _ _ _) (hc.rotated _ _ _)
    (fun x => Axes.flat_equations L H₀ horb x (R.in_flat_frame h c hc hi horb x) (hh x))

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
