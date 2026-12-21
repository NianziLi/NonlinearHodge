import NonlinearBKNMorphism.Examples.EllipticSections.Translation
import NonlinearBKNMorphism.Geometry.Graphs.Correspondence

/-!
# The product elliptic bundle and its shear morphisms

For Example 6.12 we construct the bundle of Definition 2.1 and verify
the Higgs and flat morphism conditions of §6 on it.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.Square
namespace Shear

open Complex Filter Topology Set Graphs
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff

local notation "R" => 𝓘(ℝ, ℂ)
local notation "C" => 𝓘(ℂ, ℂ)
local notation "X" => (Torus × Torus)
local notation "E" => (ℂ × ℂ)
local notation "RX" => 𝓘(ℝ, E)
local notation "pr" => (@Prod.fst Torus Torus)

theorem chartD_eq (x y : X) (hy : y ∈ (chartAt E x).source) (v : RealT ℂ ℂ y) :
    chartD ℂ ℂ x y v = v := by
  have hd : HasMFDerivAt RX RX (chartAt E x) y (ContinuousLinearMap.id ℝ E) := by
    refine ⟨(chartAt E x).continuousAt hy, ?_⟩
    have hh := (contMDiffOn_chart (n := ∞) (I := RX) (x := x)).contMDiffAt
      ((chartAt E x).open_source.mem_nhds hy)
    have ht := (hh.mdifferentiableAt (by decide)).hasMFDerivAt.2
    change HasFDerivWithinAt ((chartAt E x) ∘ (chartAt E y).symm) _
      (Set.range (@id E)) (chartAt E y y) at ht
    rw [Set.range_id, hasFDerivWithinAt_univ] at ht
    rw [← product_transition x y hy]
    exact ht.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  exact DFunLike.congr_fun hd.mfderiv v

theorem projection (x : X) (v : RealT ℂ ℂ x) :
    bundleD (B := ℂ) (V := ℂ) pr x v = (v : E).1 := DFunLike.congr_fun (derivative_fst x) v

abbrev coords {x : X} (v : RealT ℂ ℂ x) : E := v

def rotation : E →ₗ[ℝ] E := I • (LinearMap.id : E →ₗ[ℝ] E)

def fiberJ : VerticalEnd ℂ ℂ pr := fun x =>
  let r : RealT ℂ ℂ x →ₗ[ℝ] RealT ℂ ℂ x := rotation
  (r.comp (verticalSpace ℂ ℂ pr x).subtype).codRestrict _ fun a => by
    rw [LinearMap.mem_ker, projection]
    have h := a.property
    rw [LinearMap.mem_ker,projection] at h
    change I * (a.val : E).1 = 0
    rw [h,mul_zero]

theorem fiberSquare (x : X) (a : verticalSpace ℂ ℂ pr x) : fiberJ x (fiberJ x a) = -a := by
  apply Subtype.ext
  change I • I • coords a.val = -(coords a.val)
  rw [smul_smul,I_mul_I,neg_one_smul]

theorem smooth_iff (x : X) (a : (y : X) → RealT ℂ ℂ y) :
    SmoothTangentAt ℂ ℂ a x ↔ ContMDiffAt RX RX ∞ (fun y => coords (a y)) x := by
  have h : (fun y => chartD ℂ ℂ x y (a y)) =ᶠ[𝓝 x] (fun y => coords (a y)) := by
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    exact chartD_eq _ _ hy _
  exact ⟨fun k => ContMDiffAt.congr_of_eventuallyEq k h.symm,
    fun k => ContMDiffAt.congr_of_eventuallyEq k h⟩

theorem fiberSmooth : SmoothVerticalEnd ℂ ℂ pr fiberJ := by
  intro a x h
  rw [smooth_iff] at h ⊢
  exact rotation.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x h

theorem scalarD_smooth {x : X} {g : X → ℂ} (hg : ContMDiffAt RX R ∞ g x) (v : E) :
    ContMDiffAt RX R ∞ (fun y => scalarD ℂ ℂ g y v) x := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hc := (contMDiffOn_chart (I := RX) (x := x) (n := ∞)).contMDiffAt
    (e.open_source.mem_nhds hx)
  have hi := (contMDiffOn_chart_symm (I := RX) (x := x) (n := ∞)).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  have hG : ContDiffAt ℝ ∞ (g ∘ e.symm) (e x) :=
    (ContMDiffAt.comp (e x) (by rw [e.left_inv hx]; exact hg) hi).contDiffAt
  have hD : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (g ∘ e.symm) z v) (e x) :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  apply (hD.contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx,hc.continuousAt.eventually
    ((hG.of_le (m := 1) (by decide)).eventually (by decide))] with y hy hgy
  have hcy := (contMDiffOn_chart (I := RX) (x := x) (n := ∞)).contMDiffAt
    (e.open_source.mem_nhds hy)
  have hmd : MDifferentiableAt RX R (g ∘ e.symm) (e y) :=
    (show ContDiffAt ℝ 1 _ _ from hgy).contMDiffAt.mdifferentiableAt (by decide)
  have de := mfderiv_comp y hmd (hcy.mdifferentiableAt (by decide))
  have heq : (g ∘ e.symm) ∘ e =ᶠ[𝓝 y] g := by
    filter_upwards [e.open_source.mem_nhds hy] with z hz
    simp only [Function.comp_apply,e.left_inv hz]
  rw [heq.mfderiv_eq,mfderiv_eq_fderiv] at de
  have dd := DFunLike.congr_fun de v
  change scalarD ℂ ℂ g y v = fderiv ℝ (g ∘ e.symm) (e y) (chartD ℂ ℂ x y v) at dd
  exact dd.trans (congrArg (fderiv ℝ (g ∘ e.symm) (e y)) (chartD_eq x y hy v))

/-- The global vector field corresponding to differentiation in the
holomorphic fiber direction. -/
def verticalDerivative (g : X → ℂ) (x : X) :=
  (scalarD ℂ ℂ g x (0,1) + I * scalarD ℂ ℂ g x (0,-I)) / 2

theorem vertical_smooth {g : X → ℂ} {x : X} (hg : ContMDiffAt RX R ∞ g x) :
    ContMDiffAt RX R ∞ (verticalDerivative g) x := by
  have h : ContDiff ℝ ∞ (fun z : E => (z.1 + I * z.2) / 2) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_fst.add (contDiff_const.mul contDiff_snd)).mul contDiff_const
  let F := fun y => (scalarD ℂ ℂ g y (0,1),scalarD ℂ ℂ g y (0,-I))
  have hF : ContMDiffAt RX RX ∞ F x :=
    (scalarD_smooth hg (0,1)).prodMk_space (scalarD_smooth hg (0,-I))
  change ContMDiffAt RX R ∞ ((fun z : E => (z.1 + I * z.2) / 2) ∘ F) x
  exact h.contMDiff.contMDiffAt.comp x hF

theorem vertical_mul {f g : X → ℂ} {x : X} (hf : ContMDiffAt RX R ∞ f x)
    (hg : ContMDiffAt RX R ∞ g x) :
    verticalDerivative (f*g) x =
      f x * verticalDerivative g x + g x * verticalDerivative f x := by
  have h := ((hf.mdifferentiableAt (by decide)).hasMFDerivAt.mul
    (hg.mdifferentiableAt (by decide)).hasMFDerivAt).mfderiv
  have d (v : E) : scalarD ℂ ℂ (f*g) x v =
      f x * scalarD ℂ ℂ g x v + g x * scalarD ℂ ℂ f x v := DFunLike.congr_fun h v
  simp only [verticalDerivative,d]
  ring

abbrev fiberLine (x : X) := eigen10 ℂ ℂ pr fiberJ fiberSquare x

def fieldValue (x : X) (z : ℂ) : fiberLine x := by
  let a : verticalSpace ℂ ℂ pr x :=
    ⟨(0,z),projection x (0,z)⟩
  exact ⟨vec a.val ((-fiberJ x) a).val, a,rfl⟩

def coeff (x : X) (v : fiberLine x) : ℂ := (coords (vr v.val)).2

theorem coeff_spec (x : X) (v : fiberLine x) : fieldValue x (coeff x v) = v := by
  rcases v with ⟨v,a,rfl⟩
  have h := a.property
  rw [LinearMap.mem_ker,projection] at h
  have ha : (⟨(0,(coords a.val).2),projection x _⟩ :
      verticalSpace ℂ ℂ pr x) = a := by
    apply Subtype.ext
    exact Prod.ext h.symm rfl
  apply Subtype.ext
  exact congrArg (fun t : verticalSpace ℂ ℂ pr x => vec t.val ((-fiberJ x) t).val) ha

private theorem directional (D : E →ₗ[ℝ] ℂ) (z : ℂ) :
    (D (0,z) + I * D (0,-(I*z))) / 2 =
      z * ((D (0,1) + I * D (0,-I)) / 2) := by
  have h : ((0,z) : E) = z.re • ((0,1) : E) - z.im • ((0,-I) : E) := by
    ext <;> simp [real_smul]
  have k : ((0,-(I*z)) : E) = z.im • ((0,1) : E) + z.re • ((0,-I) : E) := by
    ext <;> simp [real_smul]
    exact Complex.ext (by simp) (by simp)
  rw [h,k,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [real_smul]
  conv_rhs => lhs; rw [← re_add_im z]
  linear_combination (-(z.im : ℂ)*D (0,-I)/2) * I_mul_I

theorem value_action (x : X) (z : ℂ) (g : X → ℂ) :
    tangentAction ℂ ℂ x (fieldValue x z).val g = z * verticalDerivative g x := by
  let D : E →ₗ[ℝ] ℂ := scalarD ℂ ℂ g x
  have h : -(I • ((0,z) : E)) = (0,-(I*z)) := by simp
  change (D (0,z) + I * D (-(I • ((0,z) : E)))) / 2 = _
  rw [h]
  exact directional D z

theorem field_action (a : (y : X) → fiberLine y) (g : X → ℂ) :
    fieldAction ℂ ℂ (fun y => (a y).val) g = (fun y => coeff y (a y)) * verticalDerivative g := by
  funext y
  have h := value_action y (coeff y (a y)) g
  rw [coeff_spec] at h
  exact h

theorem coeff_smooth {x : X} {a : (y : X) → fiberLine y}
    (h : SmoothComplexAt ℂ ℂ (fun y => (a y).val) x) :
    ContMDiffAt RX R ∞ (fun y => coeff y (a y)) x := by
  exact (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp x
    ((smooth_iff _ _).mp h.1)

/-- The vertical (1,0) line is involutive. In the commutator the
second derivative of the scalar germ cancels. -/
theorem fiberBracket : BracketClosed ℂ ℂ fiberLine := by
  intro a b x ha hb
  let f := fun y => coeff y (a y)
  let k := fun y => coeff y (b y)
  have hf : ContMDiffAt RX R ∞ f x := coeff_smooth ha
  have hk : ContMDiffAt RX R ∞ k x := coeff_smooth hb
  refine ⟨fieldValue x (f x * verticalDerivative k x - k x * verticalDerivative f x),?_⟩
  intro g hg
  simp only [value_action,field_action,Pi.mul_apply]
  change _ = f x * verticalDerivative (k * verticalDerivative g) x -
    k x * verticalDerivative (f * verticalDerivative g) x
  rw [vertical_mul hk (vertical_smooth hg),vertical_mul hf (vertical_smooth hg)]
  ring

theorem productTrivialization :
    SmoothTrivialization (B := ℂ) (V := ℂ) pr univ (OpenPartialHomeomorph.refl X) := by
  refine ⟨isOpen_univ, rfl,by simp,fun _ _ => rfl,?_,?_⟩
  · intro s y
    exact (contMDiffOn_chart (I := RX) (x := (s,y))).mono fun x h => ⟨h.2.1,h.2.2⟩
  · intro s y
    exact (contMDiffOn_chart_symm (I := RX) (x := (s,y))).mono fun x h => ⟨h.1,h.2.1⟩

def ellipticBundle : ComplexFiberBundleOver ℂ ℂ X Torus Torus where
  f := pr
  surjective := fun s => ⟨(s,0),rfl⟩
  smooth := contMDiff_fst (I := R) (J := R) (M := Torus) (N := Torus)
  locallyTrivial := fun s => ⟨univ,_,mem_univ s,productTrivialization⟩
  J := fiberJ
  square := fiberSquare
  smooth_J := fiberSmooth
  integrable := fiberBracket

def productJ : TotalJ ellipticBundle where
  J _ := rotation
  square x a := by
    change I • I • coords a = -(coords a)
    rw [smul_smul,I_mul_I,neg_one_smul]
  vertical _ _ := rfl
  base x a := (projection x (rotation a)).trans (congrArg (I • ·) (projection x a).symm)

def productTensor : HiggsTensor ellipticBundle where
  theta _ := 0
  linear_I _ _ := (map_zero _).symm

def productConnection : Horizontal ellipticBundle where
  lift x := (graphConnection 0).lift x
  base x _ := projection x _

variable {ψ : Torus → Torus}

def morphism (hψ : MDifferentiable C C ψ) : SmoothMorphism ellipticBundle ellipticBundle where
  map := translate ψ
  smooth := (biholomorphic hψ).1.1
  over := rfl

theorem morphism_higgs (hψ : MDifferentiable C C ψ) :
    (morphism hψ).IsHiggs productJ productJ productTensor productTensor := by
  exact ⟨fun p v => (higgs_equations hψ p v).1,fun p _ => map_zero ((morphism hψ).dv p)⟩

theorem morphism_flat (hψ : MDifferentiable C C ψ) :
    (morphism hψ).IsFlat productConnection productConnection ↔ ∀ x y, ψ x = ψ y :=
  flat_iff_constant hψ

theorem morphism_degree (hψ : MDifferentiable C C ψ) (l : ℝ) :
    graphDegree ψ l = areaDegree ψ / 2 ∧
    (graphDegree ψ l = 0 ↔ (morphism hψ).IsFlat productConnection productConnection) :=
  ⟨degree_formula hψ l,degree_zero_iff hψ l⟩

end Shear
end NonlinearBKNMorphism.Examples.Square
