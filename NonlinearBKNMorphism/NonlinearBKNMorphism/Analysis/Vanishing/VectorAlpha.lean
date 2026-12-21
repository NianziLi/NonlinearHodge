import NonlinearBKNMorphism.Analysis.Vanishing.VectorBKN

/-!
# Pullback of ∂φ and the covariant pairing

For the squared norm on the total space, α is the pullback of the
(1,0) differential along the graph. Its real and imaginary parts are
the norm differential and the Chern current. No holomorphicity of the
graph is used.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Complex ChernLu
open scoped RealInnerProductSpace Manifold ContDiff

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    [ChartedSpace E S] {n : ℕ}
    (R : ∀ p : S, ChernFrame W V n (chartAt E p)) (u : ∀ s, V s)

local instance alphaReal (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W

local notation "ctr" => (fun p : S => chartAt E p p)
local notation "z" => (fun p : S => ChernFrame.unitary (R p) u)

/-- Pullback of the holomorphic part of the real differential of the
squared norm. The type projection acts before graph pullback. -/
def alpha (p : S) (v : E) : ℂ :=
  let g := graphChart R u p
  let a := fderiv ℝ g (ctr p) v
  let d := fderiv ℝ (potential (R p).J) (g (ctr p))
  ((d a : ℂ) - I * (d (I • a) : ℂ)) / 2

variable (hu : SmoothSection R u)

include hu in
theorem alpha_eq (p : S) (v : E) :
    alpha R u p v = inner ℂ (z p (ctr p)) (differential (R p).A (z p) (ctr p) v) := by
  let x := ctr p
  let f := (R p).coeff u
  let J := (R p).J
  let A := (R p).A
  have hx := (chartAt E p).map_source (mem_chart_source E p)
  have h := (R p).chern x hx
  have hd : DifferentiableAt ℝ f x := (hu p x hx).differentiableAt (by simp)
  have hg : fderiv ℝ (graphChart R u p) x v = (v,fderiv ℝ f x v) :=
    DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hd.hasFDerivAt).fderiv v
  have hc : differential A (z p) x v =
      Chern.column J (fun w a => A x w a) x v (f x) + J x (fderiv ℝ f x v) := by
    change fderiv ℝ (fun y => Chern.realMatrix (R p).J y (f y)) x v + A x v (J x (f x)) = _
    rw [(h.diff.hasFDerivAt.clm_apply hd.hasFDerivAt).fderiv]
    simp only [Chern.column,_root_.add_apply,ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply]
    change J x (fderiv ℝ f x v) + fderiv ℝ (Chern.realMatrix J) x v (f x) + _ = _
    abel
  have he : fderiv ℝ (potential J) (x,f x) (v,fderiv ℝ f x v) =
      2 * ⟪z p x,differential A (z p) x v⟫ := by
    rw [hc]
    exact potential_derivative h _ _ _
  have hi : fderiv ℝ (potential J) (x,f x) (I • v,I • fderiv ℝ f x v) =
      -2 * ⟪I • z p x,differential A (z p) x v⟫ := by
    have hc' := current_eq_potential h hd v
    change ⟪I • z p x,differential A (z p) x v⟫ =
      -(fderiv ℝ (potential J) (x,f x) (I • v,I • fderiv ℝ f x v)) / 2 at hc'
    linarith
  dsimp only [alpha]
  rw [hg]
  change (((fderiv ℝ (potential J) (x,f x) (v,fderiv ℝ f x v)) : ℂ) -
    I * (fderiv ℝ (potential J) (x,f x) (I • v,I • fderiv ℝ f x v) : ℂ)) / 2 = _
  rw [he,hi,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_smul_left]
  change _ = inner ℂ (z p x) (differential A (z p) x v)
  generalize inner ℂ (z p x) (differential A (z p) x v) = b
  apply Complex.ext <;> simp

include hu in
theorem alpha_types (p : S) (v : E) :
    alpha R u p v = inner ℂ (z p (ctr p)) (prime (R p).A (z p) (ctr p) v) +
      inner ℂ (z p (ctr p)) (bar (R p).A (z p) (ctr p) v) := by
  rw [alpha_eq R u hu,← inner_add_right,prime,bar]
  congr 1
  module

include hu in
theorem alpha_re (p : S) (v : E) : (alpha R u p v).re = gradient R u p v := by
  rw [alpha_eq R u hu]
  exact (real_inner_eq_re_inner ℂ _ _).symm

include hu in
theorem alpha_im (p : S) (v : E) : (alpha R u p v).im = sectionCurrent R u p v := by
  rw [alpha_eq R u hu]
  change _ = ⟪I • z p (ctr p),differential (R p).A (z p) (ctr p) v⟫
  rw [real_inner_eq_re_inner ℂ,inner_smul_left]
  simp

end NonlinearBKNMorphism.Vanishing.Vector
