import NonlinearBKNMorphism.Geometry.Correspondence.PathFiberMetric

/-!
# Reduced frames over a single fiber of a suspension

A lift p of the base point and a representative g of the reduction at
p identify the reference manifold with the entire fiber. The actual
differential of this identification is a complex linear isomorphism
onto the vertical kernel. Two such choices differ by a single element
of the stabilizer, acting simultaneously on points and tangent vectors.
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

@[instance_reducible] private def frameQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance pathFiberFrameAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  frameQuotient _

/-- A metric-adapted representative over a fixed base point. -/
structure FrameAt (s : S) where
  p : PathCover K
  hp : endpoint p = s
  g : G
  hg : g • form = HarmonicReduction.family form H p

namespace FrameAt

theorem exists_of_base (s : S) : Nonempty (FrameAt L form H s) := by
  obtain ⟨p,hp⟩ := onto K s
  obtain ⟨g,hg⟩ := MulAction.ofQuotientStabilizer_mem_orbit G form (H p)
  exact ⟨⟨p,hp,g,hg⟩⟩

variable {L form H} {s : K.S.carrier} (fr : FrameAt L form H s)

def eval (y : Y) : X := (atlas K).point L fr.p (fr.g • y)

theorem projects (y : Y) : (atlas K).project L (fr.eval y) = s := fr.hp

theorem holomorphic : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,A) fr.eval :=
  ((atlas K).point_hol L fr.p).comp (actionHol L fr.g)

theorem smooth : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,A) ∞ fr.eval := real_smooth fr.holomorphic

variable [Nonempty L.Y.carrier]

/-- The whole fiber, with its inverse given by the reading coordinate
on the chosen sheet followed by the inverse action. -/
def equiv : Y ≃ {x : X // (bundleP).f x = s} where
  toFun y := ⟨fr.eval y,fr.projects y⟩
  invFun x := fr.g⁻¹ • (dev).read fr.p x.val
  left_inv y := by
    change fr.g⁻¹ • (dev).read fr.p ((dev).showPoint fr.p (fr.g • y)) = y
    rw [(dev).read_show,inv_smul_smul]
  right_inv x := by
    apply Subtype.ext
    change (dev).showPoint fr.p (fr.g • fr.g⁻¹ • (dev).read fr.p x.val) = x.val
    rw [smul_inv_smul]
    exact (dev).show_read fr.p x.val (x.property.trans fr.hp.symm)

theorem equiv_val (y : Y) : (fr.equiv y).val = fr.eval y := rfl

omit [Nonempty L.Y.carrier] in
private theorem undo (a : G) (y : Y) (v : V) :
    Global.D V V (fun t : Y => a⁻¹ • t) (a • y)
      (Global.D V V (fun t : Y => a • t) y v) = v := by
  have h : (fun t : Y => a⁻¹ • t) ∘ (fun t : Y => a • t) = id :=
    funext fun t => inv_smul_smul a t
  have h₁ := ((real_smooth (actionHol L a)) y).mdifferentiableAt (by simp)
  have h₂ := ((real_smooth (actionHol L a⁻¹)) (a • y)).mdifferentiableAt (by simp)
  have he := mfderiv_comp y h₂ h₁
  rw [h,mfderiv_id] at he
  exact DFunLike.congr_fun he.symm v

/-- The frame differential, computed in path coordinates. -/
def deriv (y : Y) : V ≃ₗ[ℝ] verticalSpace B V (bundleP).f (fr.eval y) := by
  let d := Global.D V V (fun t : Y => fr.g • t) y
  let ℓ := Global.D V A ((atlas K).point L fr.p) (fr.g • y)
  let F : V →ₗ[ℝ] verticalSpace B V (bundleP).f (fr.eval y) :=
    (ℓ.comp d).toLinearMap.codRestrict _ fun v => ((dev).vf fr.p (fr.g • y) (d v)).property
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · intro v w hv
    have h : d v = d w := (dev).vf_injective fr.p (fr.g • y) hv
    exact Function.LeftInverse.injective
      (g := fun t : V => Global.D V V (fun z : Y => fr.g⁻¹ • z) (fr.g • y) t)
      (f := d) (undo fr.g y) h
  · intro w
    obtain ⟨v,hv⟩ := (dev).vf_surjective fr.p (fr.g • y) w
    let t := Global.D V V (fun z : Y => fr.g⁻¹ • z) (fr.g • y) v
    have h : d t = v := by
      have he := undo fr.g⁻¹ (fr.g • y) v
      rw [inv_inv,inv_smul_smul] at he
      exact he
    refine ⟨t,?_⟩
    change (dev).vf fr.p (fr.g • y) (d t) = w
    rw [h,hv]

theorem deriv_apply (y : Y) (v : V) :
    fr.deriv y v = (dev).vf fr.p (fr.g • y) (Global.D V V (fun z : Y => fr.g • z) y v) := rfl

theorem deriv_val (y : Y) (v : V) :
    (fr.deriv y v).val = Global.D V A fr.eval y v := by
  have h₁ := ((real_smooth (actionHol L fr.g)) y).mdifferentiableAt (by simp)
  have h₂ := ((dev).fiber_smooth fr.p (fr.g • y)).mdifferentiableAt (by simp)
  exact DFunLike.congr_fun (mfderiv_comp y h₂ h₁).symm v

theorem deriv_complex (y : Y) (v : V) :
    fr.deriv y (Complex.I • v) = (bundleP).J (fr.eval y) (fr.deriv y v) := by
  rw [deriv_apply,deriv_apply,action_real,action_real,map_smul]
  exact (dev).vf_complex fr.p (fr.g • y) _

variable (fr' : FrameAt L form H s)
    (eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p)

omit [Nonempty L.Y.carrier] in
include eqv in
theorem transition :
    ∃ k : K₀, ∀ y : Y, fr'.eval y = fr.eval (k • y) := by
  obtain ⟨γ,hγ⟩ : ∃ γ : K.PiOne, γ • fr.p = fr'.p :=
    CoverAtlas.transitive (fr.hp.trans fr'.hp.symm)
  have hh : (L.ρ γ * fr.g) • form = HarmonicReduction.family form H fr'.p := by
    rw [mul_smul,fr.hg,← HarmonicReduction.family_equivariant L.ρ form H eqv, hγ]
  let a : HarmonicReduction.Frame («G» := G) form (HarmonicReduction.family form H) fr'.p :=
    ⟨L.ρ γ * fr.g,hh⟩
  let b : HarmonicReduction.Frame («G» := G) form (HarmonicReduction.family form H) fr'.p :=
    ⟨fr'.g,fr'.hg⟩
  obtain ⟨k,hk,_⟩ := HarmonicReduction.existsUnique_translation form a b
  have h : L.ρ γ * fr.g * k.val = fr'.g := congrArg Subtype.val hk
  refine ⟨k,fun y => ?_⟩
  symm
  apply (exact_classes L _ _ _ _).mpr
  refine ⟨γ,hγ,?_⟩
  change L.ρ γ • fr.g • (k.val • y) = fr'.g • y
  rw [← h,mul_smul,mul_smul]

include eqv in
theorem change :
    ∃ k : K₀, (∀ y : Y, fr'.eval y = fr.eval (k • y)) ∧
      ∀ (y : Y) (v : V), ((fr'.deriv y v).val : A) =
        ((fr.deriv (k • y) (Global.D V V (fun t : Y => k • t) y v)).val : A) := by
  obtain ⟨k,hk⟩ := fr.transition fr' eqv
  refine ⟨k,hk,fun y v => ?_⟩
  let κ : Y → Y := fun t => k • t
  have hκ := ((real_smooth (actionHol L k.val)) y).mdifferentiableAt (by simp)
  have h := mfderiv_comp y (f := κ) ((fr.smooth (κ y)).mdifferentiableAt (by simp)) hκ
  have he : fr.eval ∘ κ = fr'.eval := funext fun t => (hk t).symm
  rw [he] at h
  exact (fr'.deriv_val y v).trans ((DFunLike.congr_fun h v).trans
    (fr.deriv_val (κ y) _).symm)

omit [Nonempty L.Y.carrier] in
/-- The derivative of a reduced frame sends the model tensor to the
orbit tensor on the chosen lift. -/
theorem tensor (y : Y) (v w : V) :
    (HarmonicReduction.family form H fr.p).eval (fr.g • y,
      Global.D V V (fun t : Y => fr.g • t) y v,
      Global.D V V (fun t : Y => fr.g • t) y w) = form.eval (y,v,w) := by
  rw [← fr.hg]
  let d := Global.D V V (fun t : Y => fr.g • t) y
  change form.eval (fr.g⁻¹ • fr.g • y,
    SuspendedMetric.jac L.Y (fr.g⁻¹ • ·) (fr.g • y) (d v),
    SuspendedMetric.jac L.Y (fr.g⁻¹ • ·) (fr.g • y) (d w)) = _
  unfold d
  rw [inv_smul_smul,← action_real,← action_real,undo,undo]

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]

/-- In these coordinates the relative Kähler form is the given
imaginary part, independent of the representative of the reduction. -/
theorem metric (R : ReductionData L form H eqv (Z := Z))
    (h : SuspendedMetric.Kahler L.Y form) (c : Chart.Cover R.associated)
    (y : Y) (v w : V) :
    (R.metric h c).omegaRel.form (fr.eval y) (fr.deriv y v) (fr.deriv y w) =
      (form.eval (y,v,w)).im :=
  (R.metric_in_lift h c fr.p (fr.g • y)
    (Global.D V V (fun t : Y => fr.g • t) y v)
    (Global.D V V (fun t : Y => fr.g • t) y w)).trans (congrArg Complex.im (fr.tensor y v w))

end FrameAt
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
