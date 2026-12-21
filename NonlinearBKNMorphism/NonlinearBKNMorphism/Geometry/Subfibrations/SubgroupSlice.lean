import NonlinearBKNMorphism.Geometry.Subfibrations.AssociatedSubfibration
import NonlinearBKNMorphism.Geometry.Correspondence.FaithfulFundamental

/-!
# Local coordinates transverse to a subgroup

The local left inverse of the orbit map h ↦ g · ι(h) gives a transverse
coordinate. The map (x,h) ↦ (x · ι(h),r(x)) has an invertible differential.
Solving for (x,h) with r(x) = 1 yields x constant along the local right
orbits, with no global choice of quotient charts.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations.Associated

section Inverse

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]

local notation "I" => 𝓘(ℝ,E)

theorem local_right_inverse {f : X → X} {x : X}
    (hf : ContMDiffAt I I ∞ f x) (hi : Function.Injective (mfderiv I I f x)) :
    ∃ g : X → X, ContMDiffAt I I ∞ g (f x) ∧
      g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id := by
  obtain ⟨g,hg,hgf⟩ := Graphs.Immersed.leftInverse hf hi
  have hd := mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [hgf.mfderiv_eq,mfderiv_id] at hd
  have hs : Function.Surjective (show E →L[ℝ] E from mfderiv I I g (f x)) :=
    fun v => ⟨mfderiv I I f x v,DFunLike.congr_fun hd.symm v⟩
  have hj : Function.Injective (mfderiv I I g (f x)) :=
    (LinearMap.injective_iff_surjective (f := show E →ₗ[ℝ] E from
      (mfderiv I I g (f x)).toLinearMap)).mpr hs
  obtain ⟨k,_,hkg⟩ := Graphs.Immersed.leftInverse hg hj
  have h₀ : g (f x) = x := hgf.self_of_nhds
  have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    have ht := hg.continuousAt.tendsto
    rw [h₀] at ht
    exact ht
  refine ⟨g,hg,hgf,?_⟩
  filter_upwards [hkg,ht.eventually hgf,(hf.continuousAt.tendsto.comp ht).eventually hkg]
    with y hy hy' hy''
  change k (g (f (g y))) = f (g y) at hy''
  rw [show g (f (g y)) = g y from hy'] at hy''
  exact hy''.symm.trans hy

end Inverse


section Orbit

variable {X Y E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y]

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)
local notation "K" => ModelWithCorners.prod I J

def transverseMap (a : X → Y → X) (r : X → Y) (z : X × Y) := (a z.1 z.2,r z.1)

theorem transverse_injective {a : X → Y → X} {r : X → Y} {x : X} {e : Y}
    (he : ∀ w, a w e = w)
    (hd : MDifferentiableAt K I (fun z : X × Y => a z.1 z.2) (x,e))
    (hr : MDifferentiableAt I J r x)
    (hl : r ∘ a x =ᶠ[𝓝 e] id) :
    Function.Injective (mfderiv K K (transverseMap a r) (x,e)) := by
  let d : (E × F) →L[ℝ] (E × F) := mfderiv K K (transverseMap a r) (x,e)
  let l : E →L[ℝ] F := mfderiv I J r x
  let m : F →L[ℝ] E := mfderiv J I (a x) e
  have hf : MDifferentiableAt K K (transverseMap a r) (x,e) :=
    hd.prodMk (hr.comp (x,e) mdifferentiableAt_fst)
  have h₁ (v : E) : d (v,0) = (v,l v) := by
    have hi : HasMFDerivAt I K (fun w => (w,e)) x (ContinuousLinearMap.inl ℝ E F) :=
      (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
    have hc := hf.hasMFDerivAt.comp x hi
    have hh : transverseMap a r ∘ (fun w => (w,e)) = fun w => (w,r w) :=
      funext fun w => Prod.ext (he w) rfl
    have h := hc.mfderiv
    rw [hh] at h
    exact DFunLike.congr_fun (h.symm.trans
      (((hasMFDerivAt_id _).prodMk hr.hasMFDerivAt).mfderiv)) v
  have hj : HasMFDerivAt J K (fun w => (x,w)) e (ContinuousLinearMap.inr ℝ E F) :=
    (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _)
  have ha : MDifferentiableAt J I (a x) e := hd.comp e hj.mdifferentiableAt
  have h₂ (w : F) : d (0,w) = (m w,0) := by
    have hc := hf.hasMFDerivAt.comp e hj
    have h : HasMFDerivAt J K (transverseMap a r ∘ (fun t => (x,t))) e
        (m.prod 0) := ha.hasMFDerivAt.prodMk (hasMFDerivAt_const _ _)
    exact DFunLike.congr_fun (hc.mfderiv.symm.trans h.mfderiv) w
  have h₃ : ∀ w, l (m w) = w := by
    have hr' : MDifferentiableAt I J r (a x e) := by rw [he]; exact hr
    have hc := mfderiv_comp e hr' ha
    rw [hl.mfderiv_eq,mfderiv_id] at hc
    have hp : (show E →L[ℝ] F from mfderiv I J r (a x e)) = l := by rw [he]
    intro w
    exact (congrArg (fun f : E →L[ℝ] F => f (m w)) hp.symm).trans
      (DFunLike.congr_fun hc.symm w)
  change Function.Injective d
  suffices h₀ : ∀ p, d p = 0 → p = 0 by
    intro v w h
    exact sub_eq_zero.mp (h₀ (v-w) ((map_sub _ _ _).trans (sub_eq_zero.mpr h)))
  rintro ⟨v,w⟩ h
  have hv : (v,w) = (v,(0:F)) + ((0:E),w) := by simp
  rw [hv,map_add,h₁,h₂] at h
  have hu : v + m w = 0 := congrArg Prod.fst h
  have hz : l v = 0 := by simpa using congrArg Prod.snd h
  have hom := congrArg l hu
  rw [map_add,hz,h₃,zero_add,map_zero] at hom
  rw [hom,map_zero,add_zero] at hu
  exact Prod.ext hu hom



variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [Group Y] [ContinuousMul Y]

theorem orbit_slice (a : X → Y → X) (x : X)
    (he : ∀ w, a w 1 = w) (hm : ∀ w h k, a (a w h) k = a w (h*k))
    (hd : ContMDiff K I ∞ (fun z : X × Y => a z.1 z.2))
    (hi : Function.Injective (mfderiv J I (a x) 1)) :
    ∃ b : X → X, ∃ c : X → Y, b x = x ∧ c x = 1 ∧
      ∀ᶠ y in 𝓝 x, ContMDiffAt I I 1 b y ∧ ContMDiffAt I J 1 c y ∧
        a (b y) (c y) = y ∧ ∀ᶠ k in 𝓝 (1 : Y), b (a y k) = b y := by
  have ha : ContMDiffAt J I ∞ (a x) 1 :=
    (hd _).comp 1 (contMDiffAt_const.prodMk contMDiffAt_id)
  obtain ⟨r,hr,hl⟩ := Graphs.Immersed.leftInverse ha hi
  rw [he] at hr
  let f := transverseMap a r
  have h₀ : r x = 1 := by
    have h : r (a x 1) = 1 := hl.self_of_nhds
    rwa [he] at h
  have hf : ContMDiffAt K K ∞ f (x,1) :=
    (hd _).prodMk (hr.comp (x,1) contMDiffAt_fst)
  have hinj : Function.Injective (mfderiv K K f (x,1)) :=
    transverse_injective he ((hd _).mdifferentiableAt (by simp))
      (hr.mdifferentiableAt (by simp)) hl
  let _ : ChartedSpace (E × F) (X × Y) := prodChartedSpace E X F Y
  let _ : IsManifold 𝓘(ℝ,E × F) ∞ (X × Y) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod X Y
  rw [← modelWithCornersSelf_prod] at hf hinj
  obtain ⟨g,hg,hgf,hfg⟩ := local_right_inverse hf hinj
  rw [modelWithCornersSelf_prod] at hg
  have hfx : f (x,1) = (x,1) := Prod.ext (he x) h₀
  rw [hfx] at hg hfg
  have hg₀ : g (x,1) = (x,1) := by
    have h : g (f (x,1)) = (x,1) := hgf.self_of_nhds
    rwa [hfx] at h
  let b := fun z : X => (g (z,1)).1
  let c := fun z : X => (g (z,1)).2
  have h₁ : b x = x := congrArg Prod.fst hg₀
  have h₂ : c x = 1 := congrArg Prod.snd hg₀
  have hgc : ContMDiffAt I K ∞ (fun z => g (z,1)) x :=
    hg.comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have hb : ContMDiffAt I I 1 b x := hgc.fst.of_le (by simp)
  have hc : ContMDiffAt I J 1 c x := hgc.snd.of_le (by simp)
  have h₃ : Tendsto (fun z => (z,(1:Y))) (𝓝 x) (𝓝 (x,1)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  have h₄ : Tendsto (fun z => (b z,c z)) (𝓝 x) (𝓝 (x,1)) := by
    have t := hgc.continuousAt.tendsto
    rw [hg₀] at t
    exact t
  refine ⟨b,c,h₁,h₂,?_⟩
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hb,
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp hc,
    h₃.eventually hfg,h₄.eventually (eventually_eventually_nhds.mpr hgf)]
      with y hy hy' hr' hnear
  have h₅ : a (b y) (c y) = y := congrArg Prod.fst hr'
  have h₆ : r (b y) = 1 := congrArg Prod.snd hr'
  refine ⟨hy,hy',h₅,?_⟩
  have ht : Tendsto (fun k => (b y,c y * k)) (𝓝 (1:Y)) (𝓝 (b y,c y)) := by
    have h : Continuous (fun k => (b y,c y * k)) :=
      continuous_const.prodMk (continuous_const.mul continuous_id)
    simpa using (h.tendsto 1)
  filter_upwards [ht.eventually hnear] with k hk
  have hh : f (b y,c y*k) = (a y k,1) :=
    Prod.ext ((hm (b y) (c y) k).symm.trans (congrArg (fun z => a z k) h₅)) h₆
  change g (f (b y,c y*k)) = (b y,c y*k) at hk
  rw [hh] at hk
  have hh' := congrArg Prod.fst hk
  exact hh'

end Orbit


section LocalConstancy

variable {X Y E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) 1 X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) 1 Y]

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

theorem near_constant {x : X} {f : X → Y}
    (h : ∀ᶠ z in 𝓝 x, MDifferentiableAt I J f z ∧ mfderiv I J f z = 0) :
    ∀ᶠ z in 𝓝 x, f z = f x := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  let V : TopologicalSpace.Opens X := ⟨U,ho⟩
  let j := (Subtype.val : V → X)
  have hj : MDifferentiable I I j :=
    (show ContMDiff I I 1 j from contMDiff_subtype_val).mdifferentiable one_ne_zero
  have hd : MDifferentiable I J (f ∘ j) := fun z => (hU z.2).1.comp z (hj z)
  have hz (z : V) : mfderiv I J (f ∘ j) z = 0 := by
    rw [mfderiv_comp z (hU z.2).1 (hj z)]
    change (mfderiv I J f z.val).comp _ = _
    rw [(hU z.2).2]
    rfl
  have hc := Graphs.Suspension.locally_constant hd hz
  have h₀ := (IsLocallyConstant.iff_eventually_eq _).mp hc ⟨x,hx⟩
  have hm : Filter.map j (𝓝 (⟨x,hx⟩ : V)) = 𝓝 x :=
    ho.isOpenEmbedding_subtypeVal.map_nhds_eq _
  rw [← hm]
  exact h₀

end LocalConstancy


section Subgroup

variable {G H E F : Type*} [Group G] [Group H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)
local notation "K" => ModelWithCorners.prod I J

theorem subgroup_slice (ρ : H →* G) (hρ : ContMDiff J I ∞ ρ) (hi : Function.Injective ρ)
    (x : G) :
    ∃ b : G → G, ∃ c : G → H, b x = x ∧ c x = 1 ∧
      ∀ᶠ y in 𝓝 x, ContMDiffAt I I 1 b y ∧ ContMDiffAt I J 1 c y ∧
        b y * ρ (c y) = y ∧ ∀ᶠ k in 𝓝 (1 : H), b (y * ρ k) = b y := by
  let _ : ContinuousMul H :=
    ⟨(show ContMDiff (ModelWithCorners.prod J J) J ∞
      (fun z : H × H => z.1 * z.2) from contMDiff_fst.mul contMDiff_snd).continuous⟩
  let a := fun y : G => fun h : H => y * ρ h
  have h₁ (y) : a y 1 = y := by simp [a]
  have h₂ (y h k) : a (a y h) k = a y (h*k) := by simp [a,mul_assoc]
  have h₃ : ContMDiff K I ∞ (fun z : G × H => a z.1 z.2) :=
    contMDiff_fst.mul (hρ.comp contMDiff_snd)
  refine orbit_slice a x h₁ h₂ h₃ ?_
  have ha : ContMDiff J I ∞ (a x) := contMDiff_const.mul hρ
  apply Coupling.Associated.injective_of_translates
    (show Function.Injective (a x) from fun _ _ h => hi (mul_left_cancel h))
    (ha.mdifferentiable (by simp))
  intro h
  have hmul : ContMDiff I I ∞ (fun z => x * ρ h * x⁻¹ * z) :=
    contMDiff_const.mul contMDiff_id
  refine ⟨_,(hmul _).mdifferentiableAt (by simp),?_⟩
  intro k
  simp [a,mul_assoc]

end Subgroup
end NonlinearBKNMorphism.Subfibrations.Associated
