import NonlinearBKNMorphism.Geometry.Subbundles.AffineInduces
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveLiftRay
import NonlinearBKNMorphism.Geometry.Subbundles.ProjectiveVelocity

/-!
# The genuine parallel connection on a projectivization

The horizontal lift comes from the parallel transport equation in
the original vector bundle. In a fixed chart the vertical projector
is the difference between the given affine velocity and the infinitesimal
action of the connection matrix. This proves smoothness of the projector
on the tangent bundle even though the preferred frame varies.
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

local instance realParallelBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance realParallelRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "X₀" => B × Model m
local notation "W₀" => Model m
local notation "δ" => Coupling.Global.D
local notation "Fr" => Ambient m ≃ₗᵢ[ℂ] E

set_option maxHeartbeats 850000


local notation "IX" => 𝓘(ℝ,X₀)
local notation "TX" => TangentBundle IX D.Space
local notation "TT" => TangentBundle IX X₀

variable (L : D.frames.Connection)

private def affineSpeed (a : D.Space) (z v : X₀) : W₀ :=
  let p := (chartAt X₀ a).symm
  let w := D.lineFrame a (p z)
  fderiv ℝ (ratioCoord (D.preferred a)) w
    (-(L.inPlot (D.frameIndex a) (D.proj ∘ p) z v w))

private theorem speed_smooth (a : D.Space) {z : X₀} (hz : z ∈ (chartAt X₀ a).target) (v : X₀) :
    ContDiffAt ℝ ∞ (fun t : X₀ × X₀ => D.affineSpeed L a t.1 t.2) (z,v) := by
  let p := (chartAt X₀ a).symm
  let w := D.lineFrame a ∘ p
  have ha : p z ∈ D.inFrame a := (chartAt X₀ a).map_target hz
  have hp : ∀ᶠ y in 𝓝 z, ContMDiffAt IX IX ∞ p y :=
    ((chartAt X₀ a).open_target.eventually_mem hz).mono fun y hy =>
      contMDiffOn_chart_symm.contMDiffAt ((chartAt X₀ a).open_target.mem_nhds hy)
  have h₀ : ContDiffAt ℝ ∞ w z := ((D.frame_smooth ha).comp _ hp.self_of_nhds).contDiffAt
  have h₁ : index (D.preferred a) (w z) ≠ 0 := by
    change index (D.preferred a)
      (AffineLines.realize (D.preferred a) (D.coordinate (D.frameIndex a) (D.preferred a) (p z))) ≠ 0
    rw [index_realize]
    exact one_ne_zero
  have h₂ := (((ratio_smooth (D.preferred a) _ h₁).restrict_scalars ℝ).fderiv_right
    (m := ∞) (by simp)).comp z h₀
  have h₃ := L.inPlot_smooth (u := D.proj ∘ p) (D.frame_mem ha)
    (hp.mono fun y hy => (D.smooth_proj _).comp _ hy)
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have h₄ := (h₃.comp (z,v) contDiffAt_fst).clm_apply contDiffAt_snd
  have h₅ := (R.contDiff.contDiffAt.comp (z,v) h₄).clm_apply (h₀.comp (z,v) contDiffAt_fst)
  exact (h₂.comp (z,v) contDiffAt_fst).clm_apply h₅.neg

private def clip (a : D.Space) (t : TT) : TT :=
  ⟨t.1,(0,t.2.2 - D.affineSpeed L a t.1 t.2)⟩

private theorem clip_smooth (a : D.Space) {z : X₀} (hz : z ∈ (chartAt X₀ a).target) (v : X₀) :
    ContMDiffAt (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (D.clip L a) (⟨z,v⟩ : TT) := by
  let t : TT := ⟨z,v⟩
  have hv : ContMDiffAt (ModelWithCorners.prod IX IX) IX ∞
      (fun q : TT => (show X₀ from q.2)) t := by
    simpa only [trivializationAt_model_space_apply] using!
      (Bundle.contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (I := ModelWithCorners.prod IX IX)
        (x := t) (n := ∞))).2
  have h : ContDiffAt ℝ ∞ (fun q : X₀ × X₀ =>
      ((0 : B),q.2.2 - D.affineSpeed L a q.1 q.2)) (z,v) :=
    contDiffAt_const.prodMk ((contDiffAt_snd.comp (z,v) contDiffAt_snd).sub (D.speed_smooth L a hz v))
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨Bundle.contMDiffAt_proj _,?_⟩
  simp only [trivializationAt_model_space_apply]
  have hm : ContMDiffAt 𝓘(ℝ,X₀ × X₀) IX ∞ (fun q : X₀ × X₀ =>
      ((0 : B),q.2.2 - D.affineSpeed L a q.1 q.2)) (z,v) := contMDiffAt_iff_contDiffAt.mpr h
  have h₂ := hm.comp t ((Bundle.contMDiffAt_proj _).prodMk_space hv)
  exact h₂

private theorem clip_value {a x : D.Space} (hx : x ∈ D.inFrame a) (v : X₀) :
    let c := chartAt X₀ a
    let w := δ X₀ X₀ c x v
    δ X₀ X₀ c x (v - (show X₀ from D.rayLift L x (δ X₀ B D.proj x v))) =
      (0,w.2 - D.affineSpeed L a (c x) w) := by
  let c := chartAt X₀ a
  let e := D.preferred a
  let i := D.frameIndex a
  let b := δ X₀ B D.proj x v
  let u : X₀ := D.rayLift L x b
  let w := δ X₀ X₀ c x v
  let p := ContinuousLinearMap.fst ℝ B W₀
  let q := ContinuousLinearMap.snd ℝ B W₀
  let s := chartAt B (D.proj a)
  have hc : ContMDiffAt IX IX ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  have hd : ContMDiffAt IX IX ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hs : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ s (D.proj x) :=
    contMDiffOn_chart.contMDiffAt (s.open_source.mem_nhds hx.2.1)
  have hp (t : X₀) :
      (δ X₀ X₀ c x t).1 = δ B B s (D.proj x) (δ X₀ B D.proj x t) := by
    have h : realD X₀ B (p ∘ c) x = realD X₀ B (s ∘ D.proj) x := rfl
    rw [realD_comp x p.differentiableAt.mdifferentiableAt (hc.mdifferentiableAt (by simp)),
      realD_comp x (hs.mdifferentiableAt (by simp)) ((D.smooth_proj x).mdifferentiableAt (by simp)),
      realD_model,p.fderiv] at h
    exact DFunLike.congr_fun h t
  have hq : (δ X₀ X₀ c x u).2 = δ X₀ W₀ (D.coordinate i e) x u := by
    have h : realD X₀ W₀ (q ∘ c) x = realD X₀ W₀ (D.coordinate i e) x := rfl
    rw [realD_comp x q.differentiableAt.mdifferentiableAt (hc.mdifferentiableAt (by simp)),
      realD_model,q.fderiv] at h
    exact DFunLike.congr_fun h u
  have h₀ : δ X₀ X₀ c.symm (c x) w = v :=
    realD_left_inv c hx (hc.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp)) _
  have h₁ : δ X₀ B (D.proj ∘ c.symm) (c x) w = b := by
    have h := mfderiv_comp (c x)
      ((D.smooth_proj (c.symm (c x))).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
    have h' : δ X₀ B (D.proj ∘ c.symm) (c x) w =
        δ X₀ B D.proj (c.symm (c x)) (δ X₀ X₀ c.symm (c x) w) := DFunLike.congr_fun h _
    rw [h',h₀,c.left_inv hx]
  have h₂ : (δ X₀ X₀ c x u).2 = D.affineSpeed L a (c x) w := by
    rw [hq]
    change δ X₀ W₀ (D.coordinate i e) x u =
      fderiv ℝ (ratioCoord e) (D.lineFrame a (c.symm (c x)))
        (-(L.form i (D.proj (c.symm (c x))) (δ X₀ B (D.proj ∘ c.symm) (c x) w)
          (D.lineFrame a (c.symm (c x)))))
    rw [h₁,c.left_inv hx]
    exact D.rayLift_chart L (D.frame_mem hx) e (D.frame_ray hx) b
  change δ X₀ X₀ c x (v - (show X₀ from u)) = _
  rw [map_sub]
  apply Prod.ext
  · change (δ X₀ X₀ c x v).1 - (δ X₀ X₀ c x u).1 = 0
    rw [hp,hp,show δ X₀ B D.proj x u = b from D.rayLift_proj L x b]
    exact sub_self _
  · exact congrArg (w.2 - ·) h₂

theorem rayLift_smooth :
    ContMDiff (ModelWithCorners.prod IX IX) (ModelWithCorners.prod IX IX) ∞
      (fun t : TX => (⟨t.1,t.2 - D.rayLift L t.1 (δ X₀ B D.proj t.1 t.2)⟩ : TX)) := by
  intro t
  let a := t.1
  let c := chartAt X₀ a
  have ht : a ∈ c.source := mem_chart_source _ _
  have h₁ (x : D.Space) (hx : x ∈ c.source) : ContMDiffAt IX IX ∞ c x :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hx)
  have h₂ (x : D.Space) (hx : x ∈ c.source) : ContMDiffAt IX IX ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have h := (h₁ a ht).contMDiffAt_tangentMap (X := t) (m := ∞) (by simp)
  have g := (D.clip_smooth L a (c.map_source ht) (δ X₀ X₀ c a t.2)).comp t h
  apply (((h₂ a ht).contMDiffAt_tangentMap
    (X := D.clip L a ⟨c a,δ X₀ X₀ c a t.2⟩) (m := ∞) (by simp)).comp t g).congr_of_eventuallyEq
  have hπ : ContinuousAt (fun s : TX => s.1) t :=
    ((FiberBundle.continuousAt_totalSpace _ _).mp (continuousAt_id (x := t))).1
  filter_upwards [hπ.eventually (c.open_source.eventually_mem ht)] with u hu
  have e := realD_left_inv c hu ((h₁ u.1 hu).mdifferentiableAt (by simp))
    ((h₂ u.1 hu).mdifferentiableAt (by simp))
  let w : X₀ := u.2 - D.rayLift L u.1 (δ X₀ B D.proj u.1 u.2)
  exact congrArg₂ (fun (x : D.Space) (v : X₀) => (⟨x,v⟩ : TX)) (c.left_inv hu).symm
    ((e w).symm.trans (congrArg (δ X₀ X₀ c.symm (c u.1)) (D.clip_value L (a := a) hu u.2)))

/-- Horizontal lift of the projectivized connection. -/
def hLift : RealConnection B W₀ D.proj where
  smoothProjection := D.smooth_proj
  lift := D.rayLift L
  right := D.rayLift_proj L
  smooth := D.rayLift_smooth L

theorem hLift_chart {i : ι} {x : D.Space} (hi : D.proj x ∈ D.frames.baseSet i)
    (e : Fr) (he : (D.product i x).2 ∈ (affineChart e).source) (b : B) :
    let w := AffineLines.realize e (D.coordinate i e x)
    δ X₀ W₀ (D.coordinate i e) x ((D.hLift L).lift x b) =
      fderiv ℝ (ratioCoord e) w (-(L.form i (D.proj x) b w)) :=
  D.rayLift_chart L hi e he b

theorem hLift_coord {a x : D.Space} (ha : x ∈ D.inFrame a) (v : B) :
    δ X₀ W₀ (D.coordinate (D.frameIndex a) (D.preferred a)) x ((D.hLift L).lift x v) =
      fderiv ℝ (ratioCoord (D.preferred a)) (D.lineFrame a x)
        (-(L.form (D.frameIndex a) (D.proj x) v (D.lineFrame a x))) :=
  D.hLift_chart L (D.frame_mem ha) (D.preferred a) (D.frame_ray ha) v

theorem hLift_zero {i : ι} {x : D.Space} (hi : D.proj x ∈ D.frames.baseSet i)
    (e : Fr) (he : (D.product i x).2 ∈ (affineChart e).source)
    (hz : L.form i (D.proj x) = 0) (v : B) :
    δ X₀ W₀ (D.coordinate i e) x ((D.hLift L).lift x v) = 0 := by
  rw [D.hLift_chart L hi e he]
  simp [hz]


/-- Both components of the horizontal lift in any bundle chart. -/
theorem hLift_local {i : ι} {s : S} {e : Fr} {x : D.Space}
    (hx : x ∈ (D.localChart i s e).source) (v : B) :
    let w := AffineLines.realize e (D.coordinate i e x)
    δ X₀ X₀ (D.localChart i s e) x ((D.hLift L).lift x v) =
      (δ B B (chartAt B s) (D.proj x) v,
        fderiv ℝ (ratioCoord e) w (-(L.form i (D.proj x) v w))) := by
  let p := ContinuousLinearMap.fst ℝ B W₀
  let q := ContinuousLinearMap.snd ℝ B W₀
  let c := D.localChart i s e
  let a := chartAt B s
  let u : X₀ := (D.hLift L).lift x v
  have hc := (D.smooth_local i s e hx).mdifferentiableAt (by simp)
  have ha : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ a (D.proj x) :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hx.2.1)
  apply Prod.ext
  · have h : realD X₀ B (p ∘ c) x = realD X₀ B (a ∘ D.proj) x := rfl
    rw [realD_comp x p.differentiableAt.mdifferentiableAt hc,
      realD_comp x (ha.mdifferentiableAt (by simp)) ((D.smooth_proj x).mdifferentiableAt (by simp)),
      realD_model,p.fderiv] at h
    exact (DFunLike.congr_fun h u).trans
      (congrArg (δ B B a (D.proj x)) ((D.hLift L).right x v))
  · have h : realD X₀ W₀ (q ∘ c) x = realD X₀ W₀ (D.coordinate i e) x := rfl
    rw [realD_comp x q.differentiableAt.mdifferentiableAt hc,realD_model,q.fderiv] at h
    exact (DFunLike.congr_fun h u).trans (D.hLift_chart L hx.1 e hx.2.2 v)

theorem hLift_local_zero {i : ι} {s : S} {e : Fr} {x : D.Space}
    (hx : x ∈ (D.localChart i s e).source)
    (hz : L.form i (D.proj x) = 0) (v : B) :
    δ X₀ X₀ (D.localChart i s e) x ((D.hLift L).lift x v) =
      (δ B B (chartAt B s) (D.proj x) v,0) := by
  rw [D.hLift_local L hx]
  simp [hz]

variable [T2Space S] [SecondCountableTopology S]
local instance realParallelT2 : T2Space (ℙ ℂ E) := Subbundles.Projective537.projective_t2
local instance realParallelSC : SecondCountableTopology (ℙ ℂ E) := ProjectiveModel.secondCountable

/-- Horizontal lifts satisfy the pathwise line-velocity condition
used to compare the Fubini–Study form with the dual Chern form. -/
theorem hLift_parallel :
    letI := ProjectiveModel.charts D.rank
    letI := ProjectiveModel.manifold D.rank
    D.affine.Parallel L.gaugeAt (D.hLift L) := by
  let := ProjectiveModel.charts D.rank
  let := ProjectiveModel.manifold D.rank
  intro x b
  have e : L.gaugeAt (D.proj x) 0 = L.form (D.frameIndex x) (D.proj x) := by
    rw [Connection.gaugeAt,Connection.centered,add_zero,inBase_center]
    rfl
  change LineVelocity (fun y => (D.product (D.frameIndex x) y).2) x
    (-(L.gaugeAt (D.proj x) 0 b)) ((D.hLift L).lift x b)
  rw [e]
  exact D.center_velocity x b (-(L.form (D.frameIndex x) (D.proj x) b))

end NonlinearBKNMorphism.ClassicalBundles.Vector.Atlas.ProjectiveData
