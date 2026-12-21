import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedSubfibration
import NonlinearBKNMorphism.Geometry.Subfibrations.ActionFlow
import NonlinearBKNMorphism.Geometry.ClassicalBundles.GeneralPrincipalFrame

/-!
# Parallel local frames of a principal connection

A flat principal bundle admits local horizontal sections. We express
horizontality in these frames by the vanishing differential of the
fiber coordinate and allow frames to be shrunk and changed by a smooth
group-valued function.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    (D : Principal S G P E)

open ClassicalBundles.Principal
open NonlinearHodge.PaperGeometry.AssociatedHiggs

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)

local instance parallelReal (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    IsManifold 𝓘(ℝ,T.model) ∞ T.carrier := realAtlasOfComplex _ _


local instance parallelFinite (T : ComplexManifold.{u})
    [NormedSpace ℝ T.model] [IsScalarTower ℝ ℂ T.model] :
    FiniteDimensional ℝ T.model := Module.Finite.trans ℂ T.model

include D in
theorem groupLie : LieGroup K ∞ G.carrier := by
  let _ := principalLieGroup D
  exact ActionFlow.realLie (L := G.model) (G := G.carrier)

variable (Ω : PrincipalConnection D) {s : S.carrier}

def ParallelFrame (c : Frame D s) : Prop :=
  ∀ t ∈ c.dom, ∀ v : S.model,
    Ω.omega (c.sec t) (mfderiv B J c.sec t v) = 0

def FlatPrincipal : Prop := ∀ t : S.carrier, ∃ c : Frame D t, ParallelFrame D Ω c

variable (c : Frame D s)

def changeFrame {t : S.carrier} {U : Set S.carrier} (hU : IsOpen U) (ht : t ∈ U)
    (hc : U ⊆ c.dom) (g : S.carrier → G.carrier) (hg : ContMDiffOn B K ∞ g U) :
    Frame D t := by
  let _ := groupLie D
  refine ⟨U,hU,ht,fun b => D.right (c.sec b) (g b),
    fun p => (g (D.proj p))⁻¹ * c.coord p,
    D.smoothRight.comp_contMDiffOn ((c.smooth_sec.mono hc).prodMk hg),?_,?_,?_,?_⟩
  · have ha : ContMDiffOn J K ∞ (g ∘ D.proj) (D.proj ⁻¹' U) :=
      hg.comp D.smoothProj.contMDiffOn (fun _ h => h)
    exact ha.inv.mul (c.smooth_coord.mono (fun _ h => hc h))
  · intro b hb
    exact (D.over _ _).trans (c.over b (hc hb))
  · intro b hb w
    rw [D.right_mul,D.over,c.over b (hc hb),c.coord_sec b (hc hb),inv_mul_cancel_left]
  · intro p hp
    rw [D.right_mul,mul_inv_cancel_left,c.recover p (hc hp)]


theorem section_projection (v : S.model) :
    mfderiv J B D.proj (c.sec s) (mfderiv B J c.sec s v) = v := by
  have hs := (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds c.mem)).mdifferentiableAt (by simp)
  have h := mfderiv_comp s ((D.smoothProj _).mdifferentiableAt (by simp)) hs
  have he : D.proj ∘ c.sec =ᶠ[𝓝 s] id := by
    filter_upwards [c.open_dom.eventually_mem c.mem] with t ht
    exact c.over _ ht
  rw [he.mfderiv_eq,mfderiv_id] at h
  exact DFunLike.congr_fun h.symm v

theorem parallel_right (hc : ParallelFrame D Ω c)
    (t : S.carrier) (ht : t ∈ c.dom) (g : G.carrier) (v : S.model) :
    Ω.omega (D.right (c.sec t) g)
      (mfderiv B J (fun b => D.right (c.sec b) g) t v) = 0 := by
  have hs := (c.smooth_sec.contMDiffAt (c.open_dom.mem_nhds ht)).mdifferentiableAt (by simp)
  have h := mfderiv_comp t (((right_smooth D g) _).mdifferentiableAt (by simp)) hs
  refine (congrArg (Ω.omega (D.right (c.sec t) g)) (DFunLike.congr_fun h v)).trans ?_
  refine (Ω.equivariant (c.sec t) g _).trans ?_
  let m : G.model →L[ℝ] G.model := mfderiv K K (fun k : G.carrier => g⁻¹ * k * g) 1
  exact (congrArg m (hc t ht v)).trans (map_zero m)

theorem parallel_coordinate (hc : ParallelFrame D Ω c) (p : P) (hp : D.proj p ∈ c.dom)
    (u : E) (hu : Ω.omega p u = 0) : mfderiv J K c.coord p u = 0 := by
  let t := D.proj p
  let g := c.coord p
  let d : Frame D t := changeFrame D c c.open_dom hp (fun _ h => h)
    (fun _ => g) contMDiffOn_const
  have hd : d.sec t = p := c.recover _ hp
  have h₀ : Ω.omega (d.sec t) u = 0 := by rw [hd]; exact hu
  let v := mfderiv J B D.proj (d.sec t) u
  have he : u = mfderiv B J d.sec t v :=
    (horizontal_unique D Ω t d v u rfl h₀).trans
      (horizontal_unique D Ω t d v _ (section_projection D d v)
        (parallel_right D Ω c hc t hp g v)).symm
  have h₁ := (d.smooth_sec.contMDiffAt (d.open_dom.mem_nhds d.mem)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt J K c.coord (d.sec t) := by
    rw [hd]
    exact (c.smooth_coord.contMDiffAt
      ((D.smoothProj p).continuousAt.preimage_mem_nhds
        (c.open_dom.mem_nhds hp))).mdifferentiableAt (by simp)
  have h₃ := mfderiv_comp t h₂ h₁
  have h₄ : c.coord ∘ d.sec =ᶠ[𝓝 t] (fun _ => g) := by
    filter_upwards [c.open_dom.eventually_mem hp] with z hz
    exact c.coord_sec _ hz g
  rw [h₄.mfderiv_eq,mfderiv_const] at h₃
  have hm : (show E →L[ℝ] G.model from mfderiv J K c.coord (d.sec t)) u = 0 :=
    (congrArg (show E →L[ℝ] G.model from mfderiv J K c.coord (d.sec t)) he).trans
      (DFunLike.congr_fun h₃.symm v)
  rw [hd] at hm
  exact hm


private theorem cast_vertical {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {x z : X} (h : x = z) (v : TangentSpace J x) :
    (show E from cast (congrArg (fun w => TangentSpace J w) h) v) = v := by
  subst z
  rfl


theorem vertical_eq (p : P) (a : G.model) :
    (show E from verticalVelocity D p a) = mfderiv K J (D.right p) 1 a :=
  cast_vertical (D.right_one p) _

theorem coord_smooth (p : P) (hp : D.proj p ∈ c.dom) :
    ContMDiffAt J K ∞ c.coord p :=
  c.smooth_coord.contMDiffAt
    ((D.smoothProj p).continuousAt.preimage_mem_nhds (c.open_dom.mem_nhds hp))

theorem invariant_coordinate {H : ComplexManifold.{u}} [Group H.carrier]
    [NormedSpace ℝ H.model] [IsScalarTower ℝ ℂ H.model]
    (ρ : H.carrier →* G.carrier) (hρ : MDifferentiable 𝓘(ℝ,H.model) K ρ)
    (hc : ParallelFrame D Ω c) (p : P) (hp : D.proj p ∈ c.dom)
    (b : G.carrier → G.carrier) (hb : MDifferentiableAt K K b (c.coord p))
    (hi : ∀ᶠ k in 𝓝 (1:H.carrier), b (c.coord p * ρ k) = b (c.coord p))
    (u : E) (a : H.model) (hu : mfderiv 𝓘(ℝ,H.model) K ρ 1 a = Ω.omega p u) :
    mfderiv J K (b ∘ c.coord) p u = 0 := by
  let l : E →L[ℝ] G.model := mfderiv J K (b ∘ c.coord) p
  let w : E := verticalVelocity D p (Ω.omega p u)
  let v : E := u - w
  have hv : Ω.omega p v = 0 :=
    (map_sub (Ω.omega p) u w).trans
      (sub_eq_zero.mpr (Ω.reproduces _ _).symm)
  have hd := (coord_smooth D c p hp).mdifferentiableAt (by simp)
  have h₀ : l v = 0 := by
    have h := DFunLike.congr_fun (mfderiv_comp p hb hd) v
    refine h.trans ?_
    exact (congrArg (mfderiv K K b (c.coord p))
      (parallel_coordinate D Ω c hc p hp v hv)).trans (map_zero _)
  have h₁ : HasMFDerivAt J K (b ∘ c.coord) (D.right p (ρ 1)) l := by
    rw [map_one,D.right_one]
    exact (hb.comp p hd).hasMFDerivAt
  have hr : MDifferentiable K J (D.right p) :=
    (D.smoothRight.mdifferentiable (by simp)).comp
      (mdifferentiable_const.prodMk mdifferentiable_id)
  change HasMFDerivAt J K (b ∘ c.coord) ((D.right p ∘ ρ) 1) l at h₁
  have h₂ := h₁.comp (1 : H.carrier) ((hr _).hasMFDerivAt.comp 1 (hρ 1).hasMFDerivAt)
  have h₃ : (fun _ : H.carrier => b (c.coord p)) =ᶠ[𝓝 1]
      (b ∘ c.coord) ∘ (D.right p ∘ ρ) := by
    filter_upwards [hi] with k hk
    exact hk.symm.trans (congrArg b (coord_right D c _ hp (ρ k)).symm)
  have h₄ := (h₂.congr_of_eventuallyEq h₃).mfderiv
  rw [mfderiv_const] at h₄
  have h₅ : w = mfderiv K J (D.right p) (ρ 1) (mfderiv 𝓘(ℝ,H.model) K ρ 1 a) := by
    have ha : (show G.model from mfderiv 𝓘(ℝ,H.model) K ρ 1 a) = Ω.omega p u := hu
    refine (vertical_eq D _ _).trans ?_
    have hm : (show G.model →L[ℝ] E from mfderiv K J (D.right p) (ρ 1)) =
        mfderiv K J (D.right p) 1 := by rw [map_one]
    exact ((congrArg (fun m : G.model →L[ℝ] E => m (Ω.omega p u)) hm.symm).trans
      (congrArg (show G.model →L[ℝ] E from mfderiv K J (D.right p) (ρ 1)) ha.symm))
  have hw : l w = 0 := (congrArg l h₅).trans (DFunLike.congr_fun h₄.symm a)
  exact (sub_eq_zero.mp ((map_sub l u w).symm.trans h₀)).trans hw



namespace Atlas

variable {D} {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] (C : Atlas D Y)

local notation "M" => 𝓘(ℝ,S.model × Y.model)
local notation "N" => ModelWithCorners.prod B 𝓘(ℝ,Y.model)

/-- On the whole product chart of a parallel section, not just along
its central fiber, the descended lift is the product splitting. -/
theorem parallel_velocity (b : S.carrier) (hc : ParallelFrame D Ω (C.frame b))
    (x : C.Space) (hx : x ∈ (C.product b).source) (v : S.model) :
    C.velocity ℝ b x ((C.connection Ω).lift x v) = (v,0) := by
  let t := C.proj x
  let y := (C.product b x).2
  let d := C.frame b
  have ht : t ∈ d.dom := hx
  have he : C.orbitClass y (d.sec t) = x := (C.product b).left_inv hx
  have hu : HasMFDerivAt M N (C.product b) (C.orbitClass y (d.sec t))
      (C.velocity ℝ b x) := by
    rw [he]
    exact ((C.product_diff ℝ b).mdifferentiableAt hx).hasMFDerivAt
  have hv := (C.orbitClass_smooth y (d.sec t)).mdifferentiableAt (by simp)
  have hw := (d.smooth_sec.contMDiffAt (d.open_dom.mem_nhds ht)).mdifferentiableAt (by simp)
  have hf : (fun z => (z,y)) =ᶠ[𝓝 t] ((C.product b) ∘ C.orbitClass y) ∘ d.sec := by
    filter_upwards [d.open_dom.eventually_mem ht] with z hz
    exact Prod.ext (d.over z hz).symm (readFiber_section D Y d z y hz).symm
  have hd := (((hu.comp _ hv.hasMFDerivAt).comp t hw.hasMFDerivAt).congr_of_eventuallyEq hf)
  have hi : HasMFDerivAt B N (fun z => (z,y)) t (ContinuousLinearMap.inl ℝ S.model Y.model) :=
    (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
  have hd' : (show S.model × Y.model from mfderiv J M (C.orbitClass y) (d.sec t)
      (mfderiv B J d.sec t v)) = C.horizontalLift Ω x v :=
    (C.horizontal_descent Ω (d.sec t) y v (mfderiv B J d.sec t v)
      (section_projection D (atBase D b d t ht) v) (hc t ht v)).trans
      (congrArg (fun w => C.horizontalLift Ω w v) he)
  refine (congrArg (C.velocity ℝ b x) ((C.connection_lift Ω x v).trans hd'.symm)).trans ?_
  exact DFunLike.congr_fun (hd.mfderiv.symm.trans hi.mfderiv) v

end Atlas
end NonlinearBKNMorphism.Subfibrations.Associated
