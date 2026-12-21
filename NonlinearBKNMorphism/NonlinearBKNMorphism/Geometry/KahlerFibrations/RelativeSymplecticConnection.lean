import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Exterior derivative and preservation by a symplectic horizontal lift -/

noncomputable section
open Filter VectorField
open scoped Topology

namespace NonlinearHodge.PaperGeometry.RelativeSymplectic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous bilinear form, with alternation imposed as needed. -/
abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] X →L[ℝ] ℝ

/-- The exterior derivative of a two-form in real coordinates. -/
def exterior (ω : X → Form X) (p a b c : X) : ℝ :=
  fderiv ℝ ω p a b c + fderiv ℝ ω p b c a + fderiv ℝ ω p c a b

/-- The Lie derivative uses the actual bracket on vector fields. -/
def lieDerivative (ω : X → Form X) (H U W : X → X) (p : X) : ℝ :=
  fderiv ℝ (fun q => ω q (U q) (W q)) p (H p) -
    ω p (lieBracket ℝ H U p) (W p) -
    ω p (U p) (lieBracket ℝ H W p)

private theorem fderiv_form_eval {ω : X → Form X} {U W : X → X} {p : X}
    (hω : DifferentiableAt ℝ ω p) (hU : DifferentiableAt ℝ U p)
    (hW : DifferentiableAt ℝ W p) (a : X) :
    fderiv ℝ (fun q => ω q (U q) (W q)) p a =
      fderiv ℝ ω p a (U p) (W p) +
        ω p (fderiv ℝ U p a) (W p) + ω p (U p) (fderiv ℝ W p a) := by
  have h : HasFDerivAt ω (fderiv ℝ ω p) p :=
    DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := ω) (x := p) hω
  have d := congrArg (fun f : X →L[ℝ] ℝ => f a)
    ((h.clm_apply hU.hasFDerivAt).clm_apply hW.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at d
  rw [d]
  ring

/-- The exterior derivative can equally be evaluated by differentiating
scalar coefficients on constant coordinate vectors. -/
theorem exterior_eq_scalar {ω : X → Form X} {p : X}
    (hω : DifferentiableAt ℝ ω p) (a b c : X) :
    exterior ω p a b c =
      fderiv ℝ (fun q => ω q b c) p a +
        fderiv ℝ (fun q => ω q c a) p b +
        fderiv ℝ (fun q => ω q a b) p c := by
  have h (u v w : X) : fderiv ℝ (fun q => ω q v w) p u = fderiv ℝ ω p u v w := by
    simpa only [fderiv_const_apply,zero_apply,map_zero,add_zero]
      using fderiv_form_eval hω (differentiableAt_const v) (differentiableAt_const w) u
  rw [h a b c,h b c a,h c a b]
  rfl

/-- Derivatives of the two test fields cancel from the Lie derivative. -/
theorem lieDerivative_eq {ω : X → Form X} {H U W : X → X} {p : X}
    (hω : DifferentiableAt ℝ ω p) (hU : DifferentiableAt ℝ U p)
    (hW : DifferentiableAt ℝ W p) :
    lieDerivative ω H U W p =
      fderiv ℝ ω p (H p) (U p) (W p) +
        ω p (fderiv ℝ H p (U p)) (W p) + ω p (U p) (fderiv ℝ H p (W p)) := by
  unfold lieDerivative lieBracket
  rw [fderiv_form_eval hω hU hW]
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  ring

/-- For a horizontal field H, the Lie derivative tested on vertical
vectors is the exterior derivative tested on H and those two vectors.
The two horizontality equations are germs because they are differentiated. -/
theorem lieDerivative_eq_exterior_of_horizontal
    {ω : X → Form X} {H U W : X → X} {p : X}
    (hω : DifferentiableAt ℝ ω p) (hH : DifferentiableAt ℝ H p)
    (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p)
    (skew : ∀ q a b, ω q a b = -ω q b a)
    (orthU : (fun q => ω q (H q) (U p)) =ᶠ[𝓝 p] (fun _ => 0))
    (orthW : (fun q => ω q (H q) (W p)) =ᶠ[𝓝 p] (fun _ => 0)) :
    lieDerivative ω H U W p = exterior ω p (H p) (U p) (W p) := by
  have skewOrthW : (fun q => ω q (W p) (H q)) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [orthW] with q h
    exact (skew q (W p) (H q)).trans (by rw [h,neg_zero])
  have h₁ := (fderiv_form_eval hω (differentiableAt_const (W p)) hH (U p)).symm.trans
    (congrArg (fun d : X →L[ℝ] ℝ => d (U p)) skewOrthW.fderiv_eq)
  have h₂ := (fderiv_form_eval hω hH (differentiableAt_const (U p)) (W p)).symm.trans
    (congrArg (fun d : X →L[ℝ] ℝ => d (W p)) orthU.fderiv_eq)
  simp only [fderiv_const_apply,zero_apply,map_zero,
    add_zero,skew p (W p) (fderiv ℝ H p (U p)),skew p (fderiv ℝ H p (W p)) (U p)] at h₁ h₂
  have e₁ : fderiv ℝ ω p (U p) (W p) (H p) = ω p (fderiv ℝ H p (U p)) (W p) :=
    sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h₁)
  have e₂ : fderiv ℝ ω p (W p) (H p) (U p) = ω p (U p) (fderiv ℝ H p (W p)) :=
    sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h₂)
  rw [lieDerivative_eq hω hU hW, exterior,e₁,e₂]

section Product

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem exterior_add_first (ω : (B × V) → Form (B × V)) (p a b u v : B × V) :
    exterior ω p (a+b) u v = exterior ω p a u v + exterior ω p b u v := by
  simp only [exterior,map_add,ContinuousLinearMap.add_apply]
  ring

/-- Lemma 4.8 in a real product chart. Preservation of the vertical form
along the lifts of all base fields is equivalent to vertical closedness.
Here the restriction of the exterior derivative to three vertical vectors
is supplied by closedness of the symplectic forms on the fibers. -/
theorem fiber_preservation_iff_vertically_closed
    (ω : (B × V) → Form (B × V)) (lift : (B × V) → B →L[ℝ] (B × V)) (p : B × V)
    (hω : DifferentiableAt ℝ ω p) (hL : DifferentiableAt ℝ lift p)
    (projects : ∀ b, (lift p b).1 = b)
    (skew : ∀ q a b, ω q a b = -ω q b a)
    (orthogonal : ∀ᶠ q in 𝓝 p, ∀ b v, ω q (lift q b) (0,v) = 0)
    (fiber_closed : ∀ a b c : V, exterior ω p (0,a) (0,b) (0,c) = 0) :
    (∀ (b : B → B) (U W : B × V → V), DifferentiableAt ℝ b p.1 →
      DifferentiableAt ℝ U p → DifferentiableAt ℝ W p →
      lieDerivative ω (fun q => lift q (b q.1)) (fun q => (0,U q)) (fun q => (0,W q)) p = 0) ↔
    ∀ (c : B × V) (u v : V), exterior ω p c (0,u) (0,v) = 0 := by
  have identity (b : B → B) (U W : B × V → V) (hb : DifferentiableAt ℝ b p.1)
      (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p) :
      lieDerivative ω (fun q => lift q (b q.1)) (fun q => (0,U q)) (fun q => (0,W q)) p =
        exterior ω p (lift p (b p.1)) (0,U p) (0,W p) := by
    have hb' : DifferentiableAt ℝ (fun q : B × V => b q.1) p := hb.comp p differentiableAt_fst
    apply lieDerivative_eq_exterior_of_horizontal hω (hL.clm_apply hb')
      ((differentiableAt_const (0 : B)).prodMk hU) ((differentiableAt_const (0 : B)).prodMk hW) skew
    · exact orthogonal.mono fun q h => h (b q.1) (U p)
    · exact orthogonal.mono fun q h => h (b q.1) (W p)
  constructor
  · intro preserves c u v
    have hc : exterior ω p (lift p c.1) (0,u) (0,v) = 0 :=
      (identity (fun _ => c.1) (fun _ => u) (fun _ => v) (differentiableAt_const _)
        (differentiableAt_const _) (differentiableAt_const _)).symm.trans
          (preserves (fun _ => c.1) (fun _ => u) (fun _ => v) (differentiableAt_const _)
            (differentiableAt_const _) (differentiableAt_const _))
    have eq : c = lift p c.1 + (0,c.2 - (lift p c.1).2) := by
      apply Prod.ext
      · simp [projects]
      · change c.2 = (lift p c.1).2 + (c.2 - (lift p c.1).2)
        abel
    rw [eq,exterior_add_first,hc,fiber_closed,add_zero]
  · intro closed b U W hb hU hW
    exact (identity b U W hb hU hW).trans (closed _ _ _)

end Product

section HorizontalLift

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private def formBlock {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (i : Y →L[ℝ] B × V) (j : Z →L[ℝ] B × V) :
    Form (B × V) →L[ℝ] (Y →L[ℝ] Z →L[ℝ] ℝ) :=
  let post := (ContinuousLinearMap.compL ℝ Z (B × V) ℝ).flip j
  { toFun := fun ω => (post.comp ω).comp i
    map_add' := by intro ω η; ext y z; rfl
    map_smul' := by intro r ω; ext y z; rfl
    cont := (continuous_id.const_clm_comp post).clm_comp_const i }

/-- Restrict both inputs to vertical tangents. -/
def fiberBlock : Form (B × V) →L[ℝ] Form V :=
  formBlock (ContinuousLinearMap.inr ℝ B V) (ContinuousLinearMap.inr ℝ B V)

/-- Restrict the second input to vertical tangents. The first input is
the coordinate lift of the base tangent. -/
def mixedBlock : Form (B × V) →L[ℝ] (B →L[ℝ] V →L[ℝ] ℝ) :=
  formBlock (ContinuousLinearMap.inl ℝ B V) (ContinuousLinearMap.inr ℝ B V)

def FiberNondegenerate (ω : Form (B × V)) : Prop :=
  ∀ v : V, (∀ w : V, ω (0,v) (0,w) = 0) → v = 0

variable [FiniteDimensional ℝ V]

/-- The nondegenerate vertical restriction identifies the fiber tangent
with its continuous dual in finite dimension. -/
def fiberEquiv (ω : Form (B × V)) (h : FiberNondegenerate ω) : V ≃L[ℝ] (V →L[ℝ] ℝ) := by
  let e : Module.Dual ℝ V ≃ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ (V →L[ℝ] ℝ) := e.finiteDimensional
  have dim : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) :=
    (show Module.finrank ℝ (Module.Dual ℝ V) = Module.finrank ℝ V from
      Subspace.dual_finrank_eq).symm.trans e.finrank_eq
  have inj : Function.Injective (fiberBlock ω) := by
    intro u v eq
    apply sub_eq_zero.mp
    apply h
    intro w
    have hz : fiberBlock ω (u-v) = 0 := by rw [map_sub,eq,sub_self]
    exact congrArg (fun l : V →L[ℝ] ℝ => l w) hz
  exact ((fiberBlock ω).toLinearMap.linearEquivOfInjective inj dim).toContinuousLinearEquiv

@[simp] theorem fiberEquiv_apply (ω : Form (B × V)) (h : FiberNondegenerate ω) (v w : V) :
    fiberEquiv ω h v w = ω (0,v) (0,w) := rfl

/-- The orthogonal horizontal lift defined by the actual two-form.
Its vertical component is the negative inverse fiber pairing of the
mixed covector. -/
def horizontalLift (ω : Form (B × V)) (h : FiberNondegenerate ω) :
    B →L[ℝ] (B × V) :=
  (ContinuousLinearMap.id ℝ B).prod (-((fiberEquiv ω h).symm.toContinuousLinearMap.comp (mixedBlock ω)))

@[simp] theorem horizontalLift_projects (ω : Form (B × V)) (h : FiberNondegenerate ω) (b : B) :
    (horizontalLift ω h b).1 = b := rfl

theorem horizontalLift_horizontal (ω : Form (B × V)) (h : FiberNondegenerate ω) (b : B) (v : V) :
    ω (horizontalLift ω h b) (0,v) = 0 := by
  let t := (fiberEquiv ω h).symm (mixedBlock ω b)
  have ht : ω (0,t) (0,v) = ω (b,0) (0,v) :=
    congrArg (fun f : V →L[ℝ] ℝ => f v) ((fiberEquiv ω h).apply_symm_apply (mixedBlock ω b))
  change ω (b,-t) (0,v) = 0
  rw [show (b,-t) = (b,0) - ((0 : B),t) by simp, map_sub,ContinuousLinearMap.sub_apply,ht,sub_self]

/-- A vector with the specified base projection is the horizontal lift
exactly when it is orthogonal to all vertical vectors. -/
theorem eq_horizontalLift_iff (ω : Form (B × V)) (h : FiberNondegenerate ω) (z : B × V) :
    z = horizontalLift ω h z.1 ↔ ∀ v : V, ω z (0,v) = 0 := by
  constructor
  · intro eq v
    have e : ω z (0,v) = ω (horizontalLift ω h z.1) (0,v) :=
      congrArg (fun w : B × V => ω w (0,v)) eq
    exact e.trans (horizontalLift_horizontal ω h z.1 v)
  · intro orth
    apply Prod.ext (horizontalLift_projects ω h z.1).symm
    apply sub_eq_zero.mp
    apply h
    intro v
    have eq : ((0 : B),z.2-(horizontalLift ω h z.1).2) = z-horizontalLift ω h z.1 := by
      apply Prod.ext
      · change (0 : B) = z.1 - (horizontalLift ω h z.1).1
        rw [horizontalLift_projects,sub_self]
      · rfl
    rw [eq,map_sub,ContinuousLinearMap.sub_apply,orth,horizontalLift_horizontal,sub_self]

/-- The smoothness of the orthogonal lifts follows from smooth
inversion of the vertical pairing, including the zero-dimensional case. -/
theorem horizontalLift_contDiffAt (ω : (B × V) → Form (B × V))
    (nondegenerate : ∀ q, FiberNondegenerate (ω q)) {p : B × V} {n : WithTop ℕ∞}
    (hω : ContDiffAt ℝ n ω p) :
    ContDiffAt ℝ n (fun q => horizontalLift (ω q) (nondegenerate q)) p := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let e (q : B × V) := fiberEquiv (ω q) (nondegenerate q)
  have hf : ContDiff ℝ n (fiberBlock (B := B) (V := V) : Form (B × V) → Form V) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form (B × V)) (F := Form V) fiberBlock
  have hef : ContDiffAt ℝ n (fun q => (e q).toContinuousLinearMap) p :=
    hf.contDiffAt.comp p hω
  have hi : ContDiffAt ℝ n (fun q => (e q).symm.toContinuousLinearMap) p := by
    have h := (contDiffAt_map_inverse (n := n) (e p)).comp p hef
    have eq : (fun q => (e q).symm.toContinuousLinearMap) =
        ContinuousLinearMap.inverse ∘ (fun q => (e q).toContinuousLinearMap) := by
      funext q
      exact (ContinuousLinearMap.inverse_equiv (e q)).symm
    rw [eq]
    exact h
  have hmix : ContDiff ℝ n (mixedBlock (B := B) (V := V) : Form (B × V) → B →L[ℝ] V →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form (B × V)) (F := B →L[ℝ] V →L[ℝ] ℝ) mixedBlock
  have hm : ContDiffAt ℝ n (fun q => mixedBlock (ω q)) p := hmix.contDiffAt.comp p hω
  let pack := ((ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := B) (F := B) (G := V) ℝ).toContinuousLinearEquiv).toContinuousLinearMap
  have hpack : ContDiff ℝ n (pack : ((B →L[ℝ] B) × (B →L[ℝ] V)) → B →L[ℝ] B × V) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (B →L[ℝ] B) × (B →L[ℝ] V)) (F := B →L[ℝ] B × V) pack
  have hp : ContDiffAt ℝ n (fun q => pack q)
      (ContinuousLinearMap.id ℝ B,-((e p).symm.toContinuousLinearMap.comp (mixedBlock (ω p)))) :=
    hpack.contDiffAt
  let pair (q : B × V) := (ContinuousLinearMap.id ℝ B,
    -((e q).symm.toContinuousLinearMap.comp (mixedBlock (ω q))))
  have hpair : ContDiffAt ℝ n pair p := contDiffAt_const.prodMk (hi.clm_comp hm).neg
  change ContDiffAt ℝ n (fun q => pack (pair q)) p
  exact ContDiffAt.comp (f := pair) (g := fun q => pack q) p hp hpair

/-- The orthogonal connection preserves the fiber form precisely under
the vertical closure condition. Smoothness of the lift is supplied by
the original two-form. -/
theorem horizontalLift_preserves_iff (ω : (B × V) → Form (B × V))
    (nondegenerate : ∀ q, FiberNondegenerate (ω q)) (p : B × V)
    (hω : ContDiffAt ℝ 1 ω p) (skew : ∀ q a b, ω q a b = -ω q b a)
    (fiber_closed : ∀ a b c : V, exterior ω p (0,a) (0,b) (0,c) = 0) :
    (∀ (b : B → B) (U W : B × V → V), DifferentiableAt ℝ b p.1 →
      DifferentiableAt ℝ U p → DifferentiableAt ℝ W p →
      lieDerivative ω (fun q => horizontalLift (ω q) (nondegenerate q) (b q.1))
        (fun q => (0,U q)) (fun q => (0,W q)) p = 0) ↔
    ∀ (c : B × V) (u v : V), exterior ω p c (0,u) (0,v) = 0 :=
  fiber_preservation_iff_vertically_closed ω (fun q => horizontalLift (ω q) (nondegenerate q)) p
    (hω.differentiableAt (by simp))
    ((horizontalLift_contDiffAt ω nondegenerate hω).differentiableAt (by simp))
    (horizontalLift_projects (ω p) (nondegenerate p)) skew
    (Filter.Eventually.of_forall fun q => horizontalLift_horizontal (ω q) (nondegenerate q))
    fiber_closed

end HorizontalLift

end NonlinearHodge.PaperGeometry.RelativeSymplectic
