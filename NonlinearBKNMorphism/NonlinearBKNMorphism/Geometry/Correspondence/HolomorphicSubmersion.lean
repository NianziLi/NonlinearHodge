import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The relative complex structure of a holomorphic projection

A locally trivial smooth bundle with holomorphic projection carries a
vertical complex structure from its total space. In holomorphic charts
the (1,0) part of the Lie bracket is computed on arbitrary smooth scalar
germs. The vertical condition follows by testing the real brackets on
base coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Suspension.HolomorphicSubmersion
open scoped Manifold Topology ContDiff
open Complex Filter VectorField
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
universe u v w z

section Model
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {A B : E → E} {x : E}

private def rot (A : E → E) (x : E) := I • A x

private theorem rot_diff (ha : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (rot A) x := ha.const_smul I

/-- Real component in the convention v ↦ (v − iJv)/2. -/
private def bracket (A B : E → E) (x : E) :=
  (2 : ℝ)⁻¹ • (lieBracket ℝ A B x - lieBracket ℝ (rot A) (rot B) x)

private theorem bracket_rot (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
    I • bracket A B x =
      (2 : ℝ)⁻¹ • (lieBracket ℝ A (rot B) x + lieBracket ℝ (rot A) B x) := by
  unfold bracket
  rw [smul_comm]
  congr 1
  have d (A : E → E) (h : DifferentiableAt ℝ A x) :
      fderiv ℝ (rot A) x = I • fderiv ℝ A x := fderiv_fun_const_smul h I
  simp only [lieBracket, d A ha,d B hb,rot,
    smul_apply,smul_sub,smul_smul,I_mul_I,neg_one_smul]
  abel

private def act (A : E → E) (g : E → ℂ) (t : E) : ℂ :=
  (2 : ℂ)⁻¹ • (fderiv ℝ g t (A t) - I • fderiv ℝ g t (rot A t))

private theorem act_diff (ha : DifferentiableAt ℝ A x) {g : E → ℂ}
    (hg : ContDiffAt ℝ ∞ g x) :
    DifferentiableAt ℝ (act A g) x ∧
      ∀ v : E, fderiv ℝ (act A g) x v =
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun t => fderiv ℝ g t (A t)) x v -
          I * fderiv ℝ (fun t => fderiv ℝ g t (rot A t)) x v) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₁ := hd.clm_apply ha
  have h₂ := hd.clm_apply (rot_diff ha)
  refine ⟨(h₁.sub (h₂.const_smul I)).const_smul (2 : ℂ)⁻¹, ?_⟩
  intro v
  unfold act
  erw [fderiv_const_smul (h₁.sub (h₂.const_smul I)) (2 : ℂ)⁻¹,
    fderiv_sub h₁ (h₂.const_smul I), fderiv_const_smul h₂]
  rfl

private theorem model_action (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    {g : E → ℂ} (hg : ContDiffAt ℝ ∞ g x) :
    act (bracket A B) g x = act A (act B g) x - act B (act A g) x := by
  change (2 : ℂ)⁻¹ • (fderiv ℝ g x (bracket A B x) - I • fderiv ℝ g x (I • bracket A B x)) =
    (2 : ℂ)⁻¹ • (fderiv ℝ (act B g) x (A x) - I • fderiv ℝ (act B g) x (rot A x)) -
    (2 : ℂ)⁻¹ • (fderiv ℝ (act A g) x (B x) - I • fderiv ℝ (act A g) x (rot B x))
  rw [bracket_rot ha hb]
  simp only [bracket, map_smul, map_sub, map_add, real_smul, ofReal_inv, ofReal_ofNat,
    smul_eq_mul, (act_diff ha hg).2, (act_diff hb hg).2,
    fderiv_apply_lieBracket hg (by simp) ha hb,
    fderiv_apply_lieBracket hg (by simp) (rot_diff ha) (rot_diff hb),
    fderiv_apply_lieBracket hg (by simp) ha (rot_diff hb),
    fderiv_apply_lieBracket hg (by simp) (rot_diff ha) hb]
  ring_nf
  simp only [I_sq]
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem vertical_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x)
    {g : E → F} (hg : ContDiffAt ℝ ∞ g x)
    (a : ∀ᶠ t in 𝓝 x, fderiv ℝ g t (A t) = 0)
    (b : ∀ᶠ t in 𝓝 x, fderiv ℝ g t (B t) = 0) :
    fderiv ℝ g x (lieBracket ℝ A B x) = 0 := by
  have ea : (fun t => fderiv ℝ g t (A t)) =ᶠ[𝓝 x] fun _ => 0 := a
  have eb : (fun t => fderiv ℝ g t (B t)) =ᶠ[𝓝 x] fun _ => 0 := b
  rw [fderiv_apply_lieBracket hg (by simp) ha hb, ea.fderiv_eq, eb.fderiv_eq]
  simp

end Model

section Coordinates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

private theorem pull_smooth {x : X} {g : X → F} (hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g x) :
    ContDiffAt ℝ ∞ (g ∘ (chartAt E x).symm) (chartAt E x x) := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hi := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := x) (n := ∞)).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  apply ContMDiffAt.contDiffAt
  exact ContMDiffAt.comp (e x) (by rw [e.left_inv hx]; exact hg) hi

private theorem pull_deriv {x y : X} (hy : y ∈ (chartAt E x).source)
    {g : X → F} (hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) g y) (v : E) :
    fderiv ℝ (g ∘ (chartAt E x).symm) (chartAt E x y)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) y v) =
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g y v := by
  let e := chartAt E x
  have hi := (mdifferentiable_chart (I := 𝓘(ℝ,E)) x).symm.mdifferentiableAt (e.map_source hy)
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ,E)) x).mdifferentiableAt hy
  have hb : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) (g ∘ e.symm) (e y) :=
    MDifferentiableAt.comp (e y) (by rw [e.left_inv hy]; exact hg) hi
  have hd := mfderiv_comp y hb hc
  have he : (g ∘ e.symm) ∘ e =ᶠ[𝓝 y] g := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    simp only [Function.comp_apply,e.left_inv hz]
  rw [he.mfderiv_eq,mfderiv_eq_fderiv] at hd
  exact (DFunLike.congr_fun hd v).symm

private theorem chart_self (x : X) (v : E) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) x v = v :=
  DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓘(ℝ,E)) (x := x)) v

end Coordinates

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace S] [ChartedSpace B S]

variable {f : X → S} (hol : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) f)
    (smooth : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)

/-- Restriction of the complex structure of the total space. -/
def J (hol : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) f) (smooth : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) :
    VerticalEnd B V f := fun x =>
  let r : RealT B V x →ₗ[ℝ] RealT B V x :=
    I • (LinearMap.id : (B × V) →ₗ[ℝ] (B × V))
  (r.comp (verticalSpace B V f x).subtype).codRestrict _ fun a => by
    have h := (complex_iff x ((smooth x).mdifferentiableAt (by simp))).mp (hol x) a.val
    change bundleD f x (I • (show B × V from a.val)) = I • bundleD f x a.val at h
    exact h.trans (by rw [show bundleD f x a.val = 0 from a.property,smul_zero])

theorem J_val (x : X) (a : verticalSpace B V f x) :
    (J hol smooth x a).val = I • (show B × V from a.val) := rfl

theorem square (x : X) (a : verticalSpace B V f x) :
    J hol smooth x (J hol smooth x a) = -a := by
  apply Subtype.ext
  change I • I • (show B × V from a.val) = -(show B × V from a.val)
  rw [smul_smul,I_mul_I,neg_one_smul]

variable [IsManifold 𝓘(ℝ,B × V) ∞ X] [IsManifold 𝓘(ℂ,B × V) 1 X]

private theorem chart_rot {x y : X} (hy : y ∈ (chartAt (B × V) x).source) (v : B × V) :
    chartD B V x y (I • v) = I • chartD B V x y v :=
  (complex_iff y ((mdifferentiable_chart (I := 𝓘(ℝ,B × V)) x).mdifferentiableAt hy)).mp
    ((mdifferentiable_chart (I := 𝓘(ℂ,B × V)) x).mdifferentiableAt hy) v

theorem smooth_J : SmoothVerticalEnd B V f (J hol smooth) := by
  intro a x ha
  let r : (B × V) →L[ℝ] (B × V) := I • ContinuousLinearMap.id ℝ (B × V)
  have h := r.contDiff.contMDiff.contMDiffAt.comp x ha
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt (B × V) x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
  exact chart_rot hy (a y).val

abbrev Directions (x : X) := eigen10 B V f (J hol smooth) (square hol smooth) x

variable {hol smooth}

private def coords (x : X) (a : (y : X) → Directions hol smooth y) (t : B × V) : B × V :=
  let y := (chartAt (B × V) x).symm t
  chartD B V x y (vr (a y).val)

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] [IsManifold 𝓘(ℂ,B × V) 1 X] in
private theorem coords_chart {x y : X} (hy : y ∈ (chartAt (B × V) x).source)
    (a : (y : X) → Directions hol smooth y) :
    coords x a (chartAt (B × V) x y) = chartD B V x y (vr (a y).val) := by
  exact congrArg (fun t => chartD B V x t (vr (a t).val)) ((chartAt (B × V) x).left_inv hy)

omit [IsManifold 𝓘(ℂ,B × V) 1 X] in
private theorem coords_smooth {x : X} {a : (y : X) → Directions hol smooth y}
    (ha : SmoothComplexAt B V (fun y => (a y).val) x) :
    DifferentiableAt ℝ (coords x a) (chartAt (B × V) x x) :=
  (pull_smooth ha.1).differentiableAt (by simp)

private theorem action_one {x y : X} (hy : y ∈ (chartAt (B × V) x).source)
    (a : (t : X) → Directions hol smooth t) {g : X → ℂ}
    (hg : DifferentiableAt ℝ (g ∘ (chartAt (B × V) x).symm) (chartAt (B × V) x y)) :
    fieldAction B V (fun t => (a t).val) g y =
      act (coords x a) (g ∘ (chartAt (B × V) x).symm) (chartAt (B × V) x y) := by
  let e := chartAt (B × V) x
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ,B × V)) x).mdifferentiableAt hy
  have he : g =ᶠ[𝓝 y] (g ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    simp only [Function.comp_apply,e.left_inv hz]
  have hmg := (hg.mdifferentiableAt.comp y hc).congr_of_eventuallyEq he
  have hd (v : B × V) :
      scalarD B V g y v = fderiv ℝ (g ∘ e.symm) (e y) (chartD B V x y v) :=
    (pull_deriv hy hmg v).symm
  change tangentAction B V y (a y).val g =
    (2 : ℂ)⁻¹ • (fderiv ℝ (g ∘ e.symm) (e y) (coords x a (e y)) -
      I • fderiv ℝ (g ∘ e.symm) (e y) (I • coords x a (e y)))
  rw [coords_chart hy]
  rcases a y with ⟨_,v,rfl⟩
  let r : B × V := v.val
  change (scalarD B V g y r + I * scalarD B V g y (-(I • r))) / 2 =
    (2 : ℂ)⁻¹ • (fderiv ℝ (g ∘ e.symm) (e y) (chartD B V x y r) -
      I • fderiv ℝ (g ∘ e.symm) (e y) (I • chartD B V x y r))
  have hn : chartD B V x y (-(I • r)) = -chartD B V x y (I • r) :=
    map_neg (chartD B V x y) (I • r)
  rw [hd,hd,hn,chart_rot hy,map_neg,smul_eq_mul,smul_eq_mul]
  ring

private theorem action_two {x : X} (a b : (t : X) → Directions hol smooth t)
    (hb : SmoothComplexAt B V (fun y => (b y).val) x)
    {g : X → ℂ} (hg : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℂ) ∞ g x) :
    fieldAction B V (fun y => (a y).val) (fieldAction B V (fun y => (b y).val) g) x =
      act (coords x a) (act (coords x b) (g ∘ (chartAt (B × V) x).symm)) (chartAt (B × V) x x) := by
  let e := chartAt (B × V) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hd := pull_smooth hg
  have he : fieldAction B V (fun y => (b y).val) g ∘ e.symm =ᶠ[𝓝 (e x)]
      act (coords x b) (g ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      (hd.of_le (m := 1) (by simp)).eventually (by decide)] with t ht h
    have hm : DifferentiableAt ℝ (g ∘ e.symm) (e (e.symm t)) := by
      rw [e.right_inv ht]
      exact h.differentiableAt (by decide)
    have h' := action_one (e.map_target ht) b hm
    rw [e.right_inv ht] at h'
    exact h'
  rw [action_one hx a (he.differentiableAt_iff.mpr (act_diff (coords_smooth hb) hd).1)]
  unfold act
  rw [he.fderiv_eq]
  rfl

variable [IsManifold 𝓘(ℝ,B) ∞ S]

private def projection (f : X → S) (x : X) :=
  (chartAt B (f x)) ∘ f ∘ (chartAt (B × V) x).symm

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [IsManifold 𝓘(ℂ,B × V) 1 X] in
private theorem pull_projection {x y : X} (hy : y ∈ (chartAt (B × V) x).source)
    (hf : f y ∈ (chartAt B (f x)).source) (v : B × V)
    (hs : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f) :
    fderiv ℝ (projection (B := B) (V := V) f x) (chartAt (B × V) x y) (chartD B V x y v) =
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B (f x)) (f y) (bundleD (B := B) (V := V) f y v) := by
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ,B)) (f x)).mdifferentiableAt hf
  have hb := (hs y).mdifferentiableAt (by simp)
  have h := pull_deriv hy (hc.comp y hb) v
  rw [mfderiv_comp y hc hb] at h
  exact h

private theorem coords_vertical (x : X) (a : (y : X) → Directions hol smooth y) :
    ∀ᶠ t in 𝓝 (chartAt (B × V) x x),
      fderiv ℝ (projection (B := B) (V := V) f x) t (coords x a t) = 0 ∧
      fderiv ℝ (projection (B := B) (V := V) f x) t (rot (coords x a) t) = 0 := by
  let e := chartAt (B × V) x
  let d := chartAt B (f x)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using e.symm.continuousAt (e.map_source hx) |>.tendsto
  filter_upwards [e.open_target.mem_nhds (e.map_source hx),
    hc.eventually (smooth.continuous.continuousAt.eventually
      (d.open_source.eventually_mem (mem_chart_source B _)))] with t ht hf
  let y := e.symm t
  have hy : y ∈ e.source := e.map_target ht
  have he : t = e y := (e.right_inv ht).symm
  rw [he,rot,coords_chart hy]
  have hv (v : verticalSpace B V f y) :
      fderiv ℝ (projection (B := B) (V := V) f x) (e y) (chartD B V x y v.val) = 0 := by
    let r : B × V := v.val
    let D := mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B (f x)) (f y)
    have h₀ : bundleD (B := B) (V := V) f y r = 0 := v.property
    exact (pull_projection hy hf r smooth).trans ((congrArg D h₀).trans (map_zero D))
  rcases a y with ⟨_,v,rfl⟩
  exact ⟨hv v,(congrArg (fderiv ℝ (projection (B := B) (V := V) f x) (e y))
    (chart_rot hy v.val).symm).trans (hv (J hol smooth y v))⟩

private theorem bracket_vertical (x : X) (a b : (y : X) → Directions hol smooth y)
    (ha : SmoothComplexAt B V (fun y => (a y).val) x)
    (hb : SmoothComplexAt B V (fun y => (b y).val) x) :
    bracket (coords x a) (coords x b) (chartAt (B × V) x x) ∈ verticalSpace B V f x := by
  let w := bracket (coords x a) (coords x b) (chartAt (B × V) x x)
  have hx := mem_chart_source (B × V) x
  have hs := mem_chart_source B (f x)
  have hd := (contMDiffOn_chart (I := 𝓘(ℝ,B)) (x := f x) (n := ∞)).contMDiffAt
    ((chartAt B (f x)).open_source.mem_nhds hs)
  have hg : ContDiffAt ℝ ∞ (projection (B := B) (V := V) f x) (chartAt (B × V) x x) :=
    pull_smooth (hd.comp x (smooth x))
  have ca := coords_smooth ha
  have cb := coords_smooth hb
  have va := coords_vertical x a
  have vb := coords_vertical x b
  have hv : fderiv ℝ (projection (B := B) (V := V) f x) (chartAt (B × V) x x) w = 0 := by
    unfold w bracket
    rw [map_smul,map_sub,vertical_pair ca cb hg (va.mono fun _ h => h.1) (vb.mono fun _ h => h.1),
      vertical_pair (rot_diff ca) (rot_diff cb) hg (va.mono fun _ h => h.2) (vb.mono fun _ h => h.2),
      sub_self,smul_zero]
  have hh := pull_projection hx hs w smooth
  have h₀ : chartD B V x x w = w := chart_self x w
  rw [h₀,hv,chart_self] at hh
  exact hh.symm

variable (hol smooth)

/-- The vertical (1,0) distribution is involutive in arbitrary rank. -/
theorem integrable : BracketClosed B V (Directions hol smooth) := by
  intro a b x ha hb
  let e := chartAt (B × V) x
  let w := bracket (coords x a) (coords x b) (e x)
  let v : verticalSpace B V f x := ⟨w,bracket_vertical x a b ha hb⟩
  refine ⟨⟨vec v.val ((-J hol smooth x) v).val,v,rfl⟩,?_⟩
  intro g hg
  rw [action_two a b hb hg,action_two b a ha hg,
    ← model_action (coords_smooth ha) (coords_smooth hb) (pull_smooth hg)]
  have hx := mem_chart_source (B × V) x
  have hd (u : B × V) :
      scalarD B V g x u = fderiv ℝ (g ∘ e.symm) (e x) u := by
    have hh := pull_deriv hx (hg.mdifferentiableAt (by simp)) u
    rw [chart_self] at hh
    exact hh.symm
  change (scalarD B V g x w + I * scalarD B V g x (-(I • w))) / 2 =
    (2 : ℂ)⁻¹ • (fderiv ℝ (g ∘ e.symm) (e x) w -
      I • fderiv ℝ (g ∘ e.symm) (e x) (I • w))
  rw [hd,hd,map_neg,smul_eq_mul,smul_eq_mul]
  ring

variable [FiniteDimensional ℂ B] [FiniteDimensional ℝ V]
    [T2Space X] [SecondCountableTopology X] [T2Space S] [SecondCountableTopology S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]

/-- Use the complex structure of the total space on the vertical kernel
of a holomorphic projection with smooth bundle charts. -/
def bundle (f : X → S) (hol : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) f)
    (onto : Function.Surjective f) (smooth : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (localTriv : ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := V) f U e) :
    ComplexFiberBundleOver B V X S Y where
  f := f
  surjective := onto
  smooth := smooth
  locallyTrivial := localTriv
  J := J hol smooth
  square := square hol smooth
  smooth_J := smooth_J hol smooth
  integrable := integrable hol smooth

theorem bundle_J (f : X → S) (hol : MDifferentiable 𝓘(ℂ,B × V) 𝓘(ℂ,B) f)
    (onto : Function.Surjective f) (smooth : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (localTriv : ∀ s : S, ∃ (U : Set S) (e : OpenPartialHomeomorph X (S × Y)),
      s ∈ U ∧ SmoothTrivialization (B := B) (V := V) f U e)
    (x : X) (a : verticalSpace B V f x) :
    ((bundle f hol onto smooth localTriv).J x a).val = I • (show B × V from a.val) := rfl

end NonlinearBKNMorphism.Graphs.Suspension.HolomorphicSubmersion
