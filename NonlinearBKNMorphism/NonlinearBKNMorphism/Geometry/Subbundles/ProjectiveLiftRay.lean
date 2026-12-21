import NonlinearBKNMorphism.Geometry.Subbundles.ProjectivePlot
import NonlinearBKNMorphism.Geometry.Subbundles.DualFrames

/-!
# The infinitesimal projective connection in all unitary frames

The preferred-frame derivative of the ray of a parallel vector has
a scalar ambiguity. Covariance of the ambient connection transports
this ambiguity to every other frame. Affine ratios remove it.
-/

noncomputable section
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization InnerProductSpace
open Filter Set
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData

open Subbundles.Projective537.Affine
open Subfibrations.ImmersedFamily.Projective
open Subfibrations Subbundles.Projective537
open Graphs.ComplexCoordinates Sections

variable {B E : Type} {S ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ} (D : ProjectiveData B S E ι m)

local instance liftRayBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance liftRayRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000


omit [FiniteDimensional ℂ E] in
theorem index_realize (e : Fr) (z : W₀) : index e (AffineLines.realize e z) = 1 := by
  rw [index,AffineLines.realize,e.symm_apply_apply]
  rfl

omit [FiniteDimensional ℂ E] in
theorem ratio_velocity (e : Fr) {w : E} (hw : index e w ≠ 0) (M : E →L[ℂ] E)
    (u : E) (h : ∃ c : ℂ, u + M w = c • w) :
    let r := AffineLines.realize e (ratioCoord e w)
    fderiv ℝ (ratioCoord e) w u = fderiv ℝ (ratioCoord e) r (-(M r)) := by
  let z := ratioCoord e w
  let r := AffineLines.realize e z
  have hr : index e r = 1 := index_realize e z
  have he : (index e w)⁻¹ • w = r := (ratio_lift e w hw).symm
  have he' : w = index e w • r := by rw [← he,smul_inv_smul₀ hw]
  obtain ⟨c,hc⟩ := h
  obtain ⟨P,hP⟩ := ratio_deriv e w hw
  obtain ⟨Q,hQ⟩ := ratio_deriv e r (hr ▸ one_ne_zero)
  let a := fderiv ℝ (ratioCoord e) w u
  let b := fderiv ℝ (ratioCoord e) r (-(M r))
  let t := (c + P u * index e w) - Q (-(M r))
  have hu : (index e w)⁻¹ • u = c • r - M r := by
    rw [eq_sub_iff_add_eq,← he,map_smul,← smul_add,hc,smul_comm]
  have h₁ : e (direction a) = -(M r) + (c + P u * index e w) • r := by
    rw [show e (direction a) = _ from hP u,hu,add_smul,mul_smul,← he']
    abel
  have h₂ : e (direction b) = -(M r) + Q (-(M r)) • r := by
    rw [show e (direction b) = _ from hQ _,hr,inv_one,one_smul]
  have eq : direction a - direction b = t • representative z := by
    apply e.injective
    rw [map_sub,map_smul,h₁,h₂,add_sub_add_left_eq_sub,← sub_smul]
    rfl
  have ht := congrArg (fun v : Ambient m => v.ofLp.1) eq
  change (0 : ℂ) - 0 = t * 1 at ht
  rw [sub_zero,mul_one] at ht
  rw [← ht,zero_smul] at eq
  exact congrArg (fun v : Ambient m => v.ofLp.2) (sub_eq_zero.mp eq)

variable (L : D.frames.Connection)

/-- The proposed horizontal lift in the preferred coordinates. -/
def rayLift (x : D.Space) : B →ₗ[ℝ] RealT B W₀ x where
  toFun v := (v,fderiv ℝ (ratioCoord (D.preferred x)) (D.lineFrame x x)
    (-(L.form (D.frameIndex x) (D.proj x) v (D.lineFrame x x))))
  map_add' u v := by
    apply Prod.ext
    · rfl
    · simp only [map_add,add_apply,neg_add]
      rfl
  map_smul' t v := by
    apply Prod.ext
    · rfl
    · simp only [map_smul,smul_apply,RingHom.id_apply]
      rw [← smul_neg,map_smul]
      rfl

theorem rayLift_proj (x : D.Space) (v : B) :
    δ X₀ B D.proj x (D.rayLift L x v) = v := D.base_deriv _ _

theorem rayLift_radial (x : D.Space) (v : B) :
    ∃ c : ℂ, δ X₀ E (D.lineFrame x) x (D.rayLift L x v) +
      L.form (D.frameIndex x) (D.proj x) v (D.lineFrame x x) = c • D.lineFrame x x := by
  let e := D.preferred x
  let Z := D.coordinate (D.frameIndex x) e
  let w := D.lineFrame x x
  let a := L.form (D.frameIndex x) (D.proj x) v w
  have hx : x ∈ D.inFrame x := mem_chart_source X₀ x
  have hm : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,W₀) ∞ Z x :=
    D.smooth_coord _ _ (D.frame_mem hx) (D.frame_ray hx)
  have hr := ((AffineLines.realize_smooth e).restrict_scalars ℝ).contDiffAt (x := Z x)
  have hd := mfderiv_comp x (hr.contMDiffAt.mdifferentiableAt (by simp))
    (hm.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have h : δ X₀ E (D.lineFrame x) x (D.rayLift L x v) =
      e (direction (fderiv ℝ (ratioCoord e) w (-a))) := by
    refine (DFunLike.congr_fun hd (D.rayLift L x v)).trans ?_
    exact (AffineLines.realize_deriv e (Z x) (δ X₀ W₀ Z x (D.rayLift L x v))).trans
      (congrArg (fun u => e (direction u)) (D.coord_preferred x _))
  have hw : index e w = 1 := index_realize e (Z x)
  obtain ⟨P,hP⟩ := ratio_deriv e w (hw ▸ one_ne_zero)
  refine ⟨P (-a),?_⟩
  change _ + a = _ • w
  rw [h,hP,hw,inv_one,one_smul]
  abel

omit [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S] in
private theorem fixed_deriv {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {p : X₀ → D.Space} {z : X₀}
    (hp : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ p z) {f : D.Space → T}
    (hf : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,T) ∞ f (p z)) (v : X₀) :
    fderiv ℝ (f ∘ p) z v = δ X₀ T f (p z) (δ X₀ X₀ p z v) := by
  have h := mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

theorem translate_radial {i : ι} {x : D.Space} (hi : D.proj x ∈ D.frames.baseSet i) (b : B) :
    ∃ c : ℂ, δ X₀ E (D.translate x i) x (D.rayLift L x b) +
      L.form i (D.proj x) b (D.translate x i x) = c • D.translate x i x := by
  let a := chartAt X₀ x
  let p := a.symm
  let z := a x
  let v := δ X₀ X₀ a x (D.rayLift L x b)
  let u := D.proj ∘ p
  let j := D.frameIndex x
  let G := D.frames.coordChange j i ∘ u
  let r := D.lineFrame x ∘ p
  have hx : x ∈ D.inFrame x := mem_chart_source X₀ x
  have he : p z = x := a.left_inv hx
  have hp : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ p z :=
    contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds (a.map_source hx))
  have ha : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,X₀) ∞ a x :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hx)
  have hv : δ X₀ X₀ p z v = D.rayLift L x b :=
    realD_left_inv a hx (ha.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)) _
  have hu : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,B) ∞ u z := (D.smooth_proj _).comp _ hp
  have hq : u z = D.proj x := congrArg D.proj he
  have h₁ : u z ∈ D.frames.baseSet j := hq.symm ▸ D.frame_mem hx
  have h₂ : u z ∈ D.frames.baseSet i := hq.symm ▸ hi
  have h₃ : δ X₀ B u z v = b := by
    have h := mfderiv_comp z ((D.smooth_proj (p z)).mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp))
    have hh : δ X₀ B u z v = δ X₀ B D.proj (p z) (δ X₀ X₀ p z v) := DFunLike.congr_fun h v
    rw [hh,hv,he,D.rayLift_proj]
  have hr : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (D.lineFrame x) (p z) := by
    rw [he]
    exact D.frame_smooth hx
  have ht : ContMDiffAt 𝓘(ℝ,X₀) 𝓘(ℝ,E) ∞ (D.translate x i) (p z) := by
    rw [he]
    exact D.translate_smooth hx hi
  have dG : DifferentiableAt ℝ G z :=
    ((D.frames.change_smooth h₁ h₂).comp z hu).contDiffAt.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fun y => (G y).restrictScalars ℝ) z :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).differentiableAt.comp z dG
  have hh : fderiv ℝ (D.translate x i ∘ p) z v =
      G z (fderiv ℝ r z v) + fderiv ℝ G z v (r z) := by
    have h := hG.hasFDerivAt.clm_apply ((hr.comp z hp).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
    have hg : fderiv ℝ (fun y => (G y).restrictScalars ℝ) z =
        (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp (fderiv ℝ G z) :=
      ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp z dG.hasFDerivAt).fderiv
    rw [hg] at h
    exact DFunLike.congr_fun h.fderiv v
  have hg := DFunLike.congr_fun (L.inPlot_gauge h₁ h₂ hu v) (r z)
  change L.form i (u z) (δ X₀ B u z v) (G z (r z)) =
    G z (L.form j (u z) (δ X₀ B u z v) (r z)) - fderiv ℝ G z v (r z) at hg
  have ev : G z (r z) = D.translate x i (p z) := rfl
  have er : r z = D.lineFrame x x := congrArg (D.lineFrame x) he
  rw [he] at ev
  rw [h₃,hq,ev] at hg
  have et := D.fixed_deriv hp ht v
  have ef : fderiv ℝ r z v = _ := D.fixed_deriv hp hr v
  rw [hv,he] at et ef
  obtain ⟨c,hc⟩ := D.rayLift_radial L x b
  refine ⟨c,?_⟩
  rw [← et,hh,hg,add_assoc,add_sub_cancel,← map_add,ef,er,hc,map_smul]
  exact congrArg (c • ·) ((congrArg (G z) er.symm).trans ev)


theorem rayLift_chart {i : ι} {x : D.Space} (hi : D.proj x ∈ D.frames.baseSet i)
    (e : Fr) (he : (D.product i x).2 ∈ (affineChart e).source) (b : B) :
    let w := AffineLines.realize e (D.coordinate i e x)
    δ X₀ W₀ (D.coordinate i e) x (D.rayLift L x b) =
      fderiv ℝ (ratioCoord e) w (-(L.form i (D.proj x) b w)) := by
  let r := D.translate x i
  have hx : x ∈ D.inFrame x := mem_chart_source X₀ x
  obtain ⟨hn,h⟩ := D.translate_reads hx hi
  have hr : index e (r x) ≠ 0 := (chart_source e _ hn).mp (h ▸ he)
  have hu : D.coordinate i e =ᶠ[𝓝 x] ratioCoord e ∘ r := by
    filter_upwards [(chartAt X₀ x).open_source.eventually_mem hx,
      D.continuous_proj.continuousAt.eventually ((D.frames.isOpen_baseSet i).eventually_mem hi)]
      with y hy ht
    obtain ⟨hy',hp⟩ := D.translate_reads (a := x) hy ht
    exact (congrArg (affineChart e) hp).trans (chart_read e _ hy')
  have hd := hu.mfderiv_eq (I := 𝓘(ℝ,X₀)) (I' := 𝓘(ℝ,W₀))
  rw [mfderiv_comp x (((ratio_smooth e _ hr).restrict_scalars ℝ).contMDiffAt.mdifferentiableAt
      (by simp)) ((D.translate_smooth hx hi).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
  have hv : δ X₀ W₀ (D.coordinate i e) x (D.rayLift L x b) =
      fderiv ℝ (ratioCoord e) (r x) (δ X₀ E r x (D.rayLift L x b)) := DFunLike.congr_fun hd _
  dsimp only
  rw [hv,hu.eq_of_nhds]
  exact ratio_velocity e hr _ _ (D.translate_radial L hi b)

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
