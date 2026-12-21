module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.Isotropy
public import Mathlib.Tactic.Abel

/-!
# Differentiating curvature in fiber coordinates centered on a section

A local vertical field is represented by its coefficient on `B × E`. We use
constant base directions. Both the real and Dolbeault differentials on the
base are used. The vertical bracket is the ordinary vector field bracket.
The commutator appears with reversed order upon vertical differentiation at
a common zero. This accounts for the minus sign in the induced connection.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

namespace NonlinearBKNMorphism.HarmonicMetric

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Local vector field coefficient in one fixed base direction. -/
abbrev FieldCoeff (B E : Type*) := B × E → E
abbrev EndCoeff (B E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  B → E →L[ℂ] E

def fiber (W : FieldCoeff B E) (s : B) (z : E) := W (s,z)

def jet (W : FieldCoeff B E) (s : B) : E →L[ℂ] E :=
  fderiv ℂ (fiber W s) 0

/-- Only germs at the graph are used. -/
structure Regular (W : FieldCoeff B E) (s : B) : Prop where
  smooth : ContDiffAt ℝ 2 W (s,0)
  hol : ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (fiber W t) 0

variable {X Y W : FieldCoeff B E} {s : B}

lemma Regular.add (hX : Regular X s) (hY : Regular Y s) : Regular (X + Y) s :=
  ⟨hX.smooth.add hY.smooth, (hX.hol.and hY.hol).mono fun _ h => h.1.add h.2⟩

lemma Regular.smul (hW : Regular W s) (c : ℂ) : Regular (c • W) s :=
  ⟨hW.smooth.const_smul c, hW.hol.mono fun _ h => h.const_smul c⟩

lemma Regular.jet_add (hX : Regular X s) (hY : Regular Y s) :
    jet (X + Y) s = jet X s + jet Y s :=
  fderiv_add hX.hol.self_of_nhds hY.hol.self_of_nhds

lemma Regular.jet_smul (hW : Regular W s) (c : ℂ) :
    jet (c • W) s = c • jet W s :=
  fderiv_const_smul hW.hol.self_of_nhds c

/-- The vertical derivative is the restriction of the total derivative. -/
lemma jet_eq (hW : Regular W s) (e : E) :
    jet W s e = fderiv ℝ W (s,0) (0,e) := by
  have di := (hasFDerivAt_const (𝕜 := ℝ) s (0:E)).prodMk (hasFDerivAt_id (0:E))
  have h := ((hW.smooth.differentiableAt two_ne_zero).hasFDerivAt.comp (0:E) di).fderiv
  change fderiv ℝ (fiber W s) 0 = _ at h
  rw [hW.hol.self_of_nhds.fderiv_restrictScalars ℝ] at h
  exact DFunLike.congr_fun h e

private lemma second (hW : Regular W s) :
    DifferentiableAt ℝ (fderiv ℝ W) (s,0) :=
  (hW.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma jet_near (hW : Regular W s) (e : E) :
    (fun t => jet W t e) =ᶠ[𝓝 s] fun t => fderiv ℝ W (t,0) (0,e) := by
  have hg : ContinuousAt (fun t : B => (t,(0:E))) s :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have hd : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ W (t,0) :=
    hg.eventually (hW.smooth.eventually (by simp) |>.mono fun _ ht =>
      ht.differentiableAt two_ne_zero)
  filter_upwards [hd,hW.hol] with t ht hh
  have di := (hasFDerivAt_const (𝕜 := ℝ) t (0:E)).prodMk (hasFDerivAt_id (0:E))
  have h := (ht.hasFDerivAt.comp (0:E) di).fderiv
  change fderiv ℝ (fiber W t) 0 = _ at h
  rw [hh.fderiv_restrictScalars ℝ] at h
  exact DFunLike.congr_fun h e

lemma Regular.jet_diff (hW : Regular W s) (e : E) :
    DifferentiableAt ℝ (fun t => jet W t e) s := by
  have di := (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (0:E) s)
  have d := ((second hW).hasFDerivAt.comp s di).clm_apply
    (hasFDerivAt_const ((0:B),e) s)
  exact d.differentiableAt.congr_of_eventuallyEq (jet_near hW e)

/-- Base derivative and base (0,1)-derivative of the field coefficient. -/
def base (W : FieldCoeff B E) (v : B) : FieldCoeff B E :=
  fun q => fderiv ℝ W q (v,0)

def dbar (W : FieldCoeff B E) (v : B) : FieldCoeff B E :=
  (2:ℂ)⁻¹ • (base W v + Complex.I • base W (Complex.I • v))

/-- Derivatives of a coefficient of a linear connection, on a constant test vector. -/
def derivEnd (A : EndCoeff B E) (v s : B) (e : E) :=
  fderiv ℝ (fun t => A t e) s v

def dbarEnd (A : EndCoeff B E) (v s : B) (e : E) :=
  (2:ℂ)⁻¹ • (derivEnd A v s e + Complex.I • derivEnd A (Complex.I • v) s e)

lemma diff_base (hW : Regular W s) (v : B) :
    DifferentiableAt ℝ (fiber (base W v) s) 0 := by
  have di := (hasFDerivAt_const (𝕜 := ℝ) s (0:E)).prodMk (hasFDerivAt_id (0:E))
  exact (((second hW).hasFDerivAt.comp (0:E) di).clm_apply
    (hasFDerivAt_const (v,(0:E)) (0:E))).differentiableAt

lemma vertical_base (hW : Regular W s) (v : B) (e : E) :
    fderiv ℝ (fiber (base W v) s) 0 e = derivEnd (jet W) v s e := by
  have dz := (hasFDerivAt_const (𝕜 := ℝ) s (0:E)).prodMk (hasFDerivAt_id (0:E))
  have ds := (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (0:E) s)
  have dl := ((second hW).hasFDerivAt.comp (0:E) dz).clm_apply
    (hasFDerivAt_const (v,(0:E)) (0:E))
  have dr := ((second hW).hasFDerivAt.comp s ds).clm_apply
    (hasFDerivAt_const ((0:B),e) s)
  unfold derivEnd
  rw [(jet_near hW e).fderiv_eq]
  refine (DFunLike.congr_fun dl.fderiv e).trans ?_
  refine Eq.trans ?_ (DFunLike.congr_fun dr.fderiv v).symm
  simp only [add_apply, flip_apply, comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    map_zero, zero_add, Function.comp_apply]
  exact (hW.smooth.isSymmSndFDerivAt (by simp)).eq (0,e) (v,0)

lemma diff_dbar (hW : Regular W s) (v : B) :
    DifferentiableAt ℝ (fiber (dbar W v) s) 0 :=
  ((diff_base hW v).add ((diff_base hW (Complex.I • v)).const_smul Complex.I)).const_smul
    ((2:ℂ)⁻¹)

lemma vertical_dbar (hW : Regular W s) (v : B) (e : E) :
    fderiv ℝ (fiber (dbar W v) s) 0 e = dbarEnd (jet W) v s e := by
  change fderiv ℝ ((2:ℂ)⁻¹ • (fiber (base W v) s +
    Complex.I • fiber (base W (Complex.I • v)) s)) 0 e = _
  have h := (diff_base hW (Complex.I • v)).const_smul Complex.I
  rw [fderiv_const_smul ((diff_base hW v).add h), fderiv_add (diff_base hW v) h,
    fderiv_const_smul (diff_base hW (Complex.I • v))]
  simp only [smul_apply, add_apply, vertical_base hW, dbarEnd]

/-- Fiberwise derivative in the direction of another field. -/
def act (X Y : FieldCoeff B E) : FieldCoeff B E := fun q =>
  fderiv ℝ Y q (0,X q)

def vbracket (X Y : FieldCoeff B E) : FieldCoeff B E := act X Y - act Y X

private lemma diff_act (hX : Regular X s) (hY : Regular Y s) :
    DifferentiableAt ℝ (fiber (act X Y) s) 0 := by
  have di := (hasFDerivAt_const (𝕜 := ℝ) s (0:E)).prodMk (hasFDerivAt_id (0:E))
  have dx := (hasFDerivAt_const (𝕜 := ℝ) (0:B) (0:E)).prodMk
    ((hX.smooth.differentiableAt two_ne_zero).hasFDerivAt.comp (0:E) di)
  exact (((second hY).hasFDerivAt.comp (0:E) di).clm_apply dx).differentiableAt

lemma vertical_act (hX : Regular X s) (hY : Regular Y s)
    (hx : X (s,0) = 0) (e : E) :
    fderiv ℝ (fiber (act X Y) s) 0 e = jet Y s (jet X s e) := by
  have di := (hasFDerivAt_const (𝕜 := ℝ) s (0:E)).prodMk (hasFDerivAt_id (0:E))
  have dx := (hasFDerivAt_const (𝕜 := ℝ) (0:B) (0:E)).prodMk
    ((hX.smooth.differentiableAt two_ne_zero).hasFDerivAt.comp (0:E) di)
  have d := ((second hY).hasFDerivAt.comp (0:E) di).clm_apply dx
  refine (DFunLike.congr_fun d.fderiv e).trans ?_
  simp only [comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    Function.comp_apply, hx, show ((0:B),(0:E)) = 0 from rfl, map_zero, add_zero, jet_eq hX, jet_eq hY]

lemma diff_bracket (hX : Regular X s) (hY : Regular Y s) :
    DifferentiableAt ℝ (fiber (vbracket X Y) s) 0 :=
  (diff_act hX hY).sub (diff_act hY hX)

theorem vertical_bracket (hX : Regular X s) (hY : Regular Y s)
    (hx : X (s,0) = 0) (hy : Y (s,0) = 0) (e : E) :
    fderiv ℝ (fiber (vbracket X Y) s) 0 e =
      jet Y s (jet X s e) - jet X s (jet Y s e) := by
  change fderiv ℝ (fiber (act X Y) s - fiber (act Y X) s) 0 e = _
  rw [fderiv_sub (diff_act hX hY) (diff_act hY hX), sub_apply, vertical_act hX hY hx,
    vertical_act hY hX hy]

end NonlinearBKNMorphism.HarmonicMetric
