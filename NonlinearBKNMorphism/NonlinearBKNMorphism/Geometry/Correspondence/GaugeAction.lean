import NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat

/-!
# Differential of a moving group action

The compensating motion in the fiber is the fundamental field of
the left logarithmic derivative. Its sign follows from the inverse
orbit convention by differentiating a constant product.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Global
open scoped Manifold Topology ContDiff

variable {G E Y V B T : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V Y]
    [MulAction G Y] [ContMDiffSMul 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace T] [ChartedSpace B T]

local notation "JG" => 𝓘(ℝ,E)
local notation "JY" => 𝓘(ℝ,V)
local notation "JB" => 𝓘(ℝ,B)

private def actionD (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V Y] (k : G) (y : Y) : (E × V) →L[ℝ] V :=
  mfderiv (𝓘(ℝ,E).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) (fun p : G × Y => p.1 • p.2) (k,y)

omit [LieGroup JG ∞ G] in
private theorem derivative_pair {g : T → G} {f : T → Y} {t : T}
    (hg : MDifferentiableAt JB JG g t) (hf : MDifferentiableAt JB JY f t) (a : B) :
    D B V (fun u => g u • f u) t a =
      actionD E V (g t) (f t) (D B E g t a,D B V f t a) := by
  have hs : ContMDiff ((JG).prod JY) JY ∞ (fun p : G × Y => p.1 • p.2) := contMDiff_smul
  have h := mfderiv_comp t (f := fun u => (g u,f u))
    (hs.mdifferentiable (by simp) (g t,f t)) (hg.prodMk hf)
  rw [mfderiv_prodMk hg hf] at h
  exact DFunLike.congr_fun h a

omit [LieGroup JG ∞ G] in
private theorem derivative_second (k : G) (y : Y) (v : V) :
    actionD E V k y (0,v) = D V V (fun z : Y => k • z) y v := by
  have h : MDifferentiableAt JY JG (fun _ : Y => k) y := mdifferentiableAt_const
  have he := derivative_pair h mdifferentiableAt_id v
  unfold D at he
  rw [mfderiv_id, mfderiv_const] at he
  exact he.symm

private theorem derivative_cancel {g : T → G} {t : T}
    (hg : MDifferentiableAt JB JG g t) (y : Y) (a : B) :
    actionD E V (g t) y
      (D B E g t a, fundamental G E V y
        (D E E (fun v : G => (g t)⁻¹ * v) (g t) (D B E g t a))) = 0 := by
  let l : G → G := fun v => (g t)⁻¹ * v
  let o : G → Y := fun k => k⁻¹ • y
  let r := o ∘ (l ∘ g)
  have hl : ContMDiff JG JG ∞ l := contMDiff_const.mul contMDiff_id
  have ho : ContMDiff JG JY ∞ o := smooth_inverse_orbit y
  have he : l (g t) = 1 := inv_mul_cancel _
  have hr : r t = y := by simp [r,o,he]
  have hc : (fun u => g u • r u) = (fun _ => g t • y) := by
    funext u
    simp [r,o,l,mul_smul]
  have hd := hl.mdifferentiable (by simp) (g t)
  have hi := ho.mdifferentiable (by simp) (l (g t))
  have hx : D B V r t a =
      fundamental G E V y (D E E l (g t) (D B E g t a)) := by
    have h := mfderiv_comp t hi (hd.comp t hg)
    rw [mfderiv_comp t hd hg] at h
    refine (DFunLike.congr_fun h a).trans ?_
    change D E V o (l (g t)) (D E E l (g t) (D B E g t a)) = _
    rw [he]
    rfl
  have h := derivative_pair (f := r) hg (hi.comp t (hd.comp t hg)) a
  rw [hc,hr,hx] at h
  refine h.symm.trans ?_
  unfold D
  rw [mfderiv_const]
  rfl

/-- The differential for maps with a common parameter manifold. -/
theorem gauge_action_param {g : T → G} {f : T → Y} {t : T}
    (hg : MDifferentiableAt JB JG g t) (hf : MDifferentiableAt JB JY f t) (a : B) :
    D B V (fun u => g u • f u) t a = D V V (fun z : Y => g t • z) (f t)
      (D B V f t a - fundamental G E V (f t)
        (D E E (fun v : G => (g t)⁻¹ * v) (g t) (D B E g t a))) := by
  let w := fundamental G E V (f t) (D E E (fun v : G => (g t)⁻¹ * v) (g t) (D B E g t a))
  have h : (D B E g t a,D B V f t a) = (D B E g t a,w) + (0,D B V f t a - w) :=
    Prod.ext (add_zero _).symm (by simp only [Prod.snd_add]; abel)
  rw [derivative_pair hg hf,h,map_add,derivative_cancel hg,zero_add,derivative_second]

variable {g : B → G} {f : B → Y} {t : B}

theorem gauge_action_deriv (hg : MDifferentiableAt JB JG g t)
    (hf : MDifferentiableAt JB JY f t) (a : B) :
    D B V (fun u => g u • f u) t a = D V V (fun z : Y => g t • z) (f t)
      (D B V f t a - fundamental G E V (f t) (gaugeForm E g t a)) :=
  gauge_action_param hg hf a

omit [LieGroup JG ∞ G] in
theorem gauge_action_fst_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : B × W → Y} {z : W}
    (hg : ContMDiffAt JB JG ∞ g t) (hf : ContMDiffAt 𝓘(ℝ,B × W) JY ∞ f (t,z)) :
    ContMDiffAt 𝓘(ℝ,B × W) JY ∞ (fun p => g p.1 • f p) (t,z) :=
  (hg.comp (f := Prod.fst) (t,z) contDiffAt_fst.contMDiffAt).smul hf

/-- A chart parameterization where only the first factor moves the
frame. No projection term enters the action's logarithmic derivative
from the second factor. -/
theorem gauge_action_fst_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : B × W → Y} {z : W}
    (hg : MDifferentiableAt JB JG g t) (hf : MDifferentiableAt 𝓘(ℝ,B × W) JY f (t,z))
    (a : B) (v : W) :
    D (B × W) V (fun p => g p.1 • f p) (t,z) (a,v) =
      D V V (fun y : Y => g t • y) (f (t,z))
        (D (B × W) V f (t,z) (a,v) - fundamental G E V (f (t,z)) (gaugeForm E g t a)) := by
  have h₁ : MDifferentiableAt 𝓘(ℝ,B × W) JB (Prod.fst : B × W → B) (t,z) :=
    differentiableAt_fst.mdifferentiableAt
  have h := gauge_action_param (g := g ∘ Prod.fst) (hg.comp (t,z) h₁) hf (a,v)
  unfold D at h
  rw [mfderiv_comp (t,z) hg h₁,mfderiv_eq_fderiv,fderiv_fst] at h
  exact h

local instance : ChartedSpace (B × V) (B × Y) := prodChartedSpace B B V Y

omit [LieGroup JG ∞ G] in
theorem gauge_action_prod_smooth (hg : ContMDiffAt JB JG ∞ g t) (y : Y) :
    ContMDiffAt 𝓘(ℝ,B × V) JY ∞ (fun p : B × Y => g p.1 • p.2) (t,y) := by
  rw [modelWithCornersSelf_prod]
  have hc : ContMDiffAt ((JB).prod JY) JG ∞ (g ∘ Prod.fst) (t,y) :=
    hg.comp (t,y) contMDiffAt_fst
  exact hc.smul contMDiffAt_snd

theorem gauge_action_prod_deriv (hg : MDifferentiableAt JB JG g t) (y : Y) (a : B) (v : V) :
    D (B × V) V (fun p : B × Y => g p.1 • p.2) (t,y) (a,v) =
      D V V (fun z : Y => g t • z) y (v - fundamental G E V y (gaugeForm E g t a)) := by
  have h₁ : MDifferentiableAt 𝓘(ℝ,B × V) JB (Prod.fst : B × Y → B) (t,y) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst
  have h₂ : MDifferentiableAt 𝓘(ℝ,B × V) JY (Prod.snd : B × Y → Y) (t,y) := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have h := gauge_action_param (g := g ∘ Prod.fst) (hg.comp (t,y) h₁) h₂ (a,v)
  unfold D at h
  rw [mfderiv_comp (t,y) hg h₁,modelWithCornersSelf_prod,mfderiv_fst,mfderiv_snd] at h
  exact h

end NonlinearBKNMorphism.Coupling.Associated
