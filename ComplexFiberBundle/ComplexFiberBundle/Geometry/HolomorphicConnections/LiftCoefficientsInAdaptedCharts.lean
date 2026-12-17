import ComplexFiberBundle.Geometry.HolomorphicConnections.VerticalConnectionCoordinates
import ComplexFiberBundle.Analysis.ComplexAnalysis.RealComplexDerivative
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open scoped Topology ContDiff
open Set Filter
open NzLean.DifferentialGeometry.Bundle214
open NonlinearHodge.PaperGeometry
namespace NzLean.AdaptedLifts

variable {B V : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- Biholomorphic change on two open sets, with total representatives of
the maps. Nothing is imposed on their values outside those sets. -/
structure Bi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A A' : Set E) (f k : E → E) : Prop where
  h₁ : DifferentiableOn ℂ f A
  h₂ : DifferentiableOn ℂ k A'
  toTarget : MapsTo f A A'
  toSource : MapsTo k A' A
  left : LeftInvOn k f A
  right : LeftInvOn f k A'

theorem Bi.leftDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A A' : Set E} {f k : E → E} (h : Bi A A' f k) (o : IsOpen A) (o' : IsOpen A')
    {x : E} (hx : x ∈ A) (v : E) :
    fderiv ℂ k (f x) (fderiv ℂ f x v) = v := by
  have e : k ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [o.mem_nhds hx] with p hp
    exact h.left hp
  have F := (h.h₁.differentiableAt (o.mem_nhds hx)).hasFDerivAt
  have G := (h.h₂.differentiableAt (o'.mem_nhds (h.toTarget hx))).hasFDerivAt
  have H := (G.comp x F).fderiv.symm.trans (e.fderiv_eq.trans fderiv_id)
  exact congrArg (fun L : E →L[ℂ] E => L v) H

theorem Bi.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A A' : Set E} {f k : E → E} (h : Bi A A' f k) : Bi A' A k f :=
  ⟨h.h₂, h.h₁, h.toSource, h.toTarget, h.right, h.left⟩

def slice (Ω : Set (B × V)) (s : B) := {z | (s,z) ∈ Ω}

omit [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
theorem openSlice {Ω : Set (B × V)} (o : IsOpen Ω) (s : B) :
    IsOpen (slice Ω s) :=
  o.preimage (continuous_const.prodMk continuous_id)

/-- The same assumptions on the change of coordinates suffice with only
two real derivatives of the second component; the inverse need only be
holomorphic in each fiber. -/
structure Change (B V : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] where
  U : Set B
  U' : Set B
  Ω : Set (B × V)
  Ω' : Set (B × V)
  oU : IsOpen U
  oU' : IsOpen U'
  o : IsOpen Ω
  o' : IsOpen Ω'
  base : ∀ x ∈ Ω, x.1 ∈ U
  σ : B → B
  τ : B → B
  iso : Bi U U' σ τ
  g : B × V → V
  k : B → V → V
  reg : ContDiffOn ℝ 2 g Ω
  fibers : ∀ s ∈ U, Bi (slice Ω s) (slice Ω' (σ s)) (fun z => g (s,z)) (k s)

/-- Complexification in the real basis 1,i of ℂ, using the bundle
coordinates already available in this project. In particular the
projection p sends u+i v to u + Jv, with no factor 1/2. -/
def p (Z : CVec V) : V := vr Z + Complex.I • vi Z

/-- Under w ⊗ a ↦ a • (w,0), the projection is precisely scalar evaluation. -/
theorem p_tensor (w : V) (a : ℂ) : p (a • vec w 0) = a • w := by
  rw [p, vr_smul, vi_smul, vr_vec, vi_vec, smul_zero, smul_zero, sub_zero,
    zero_add, smul_comm Complex.I a.im, complex_smul_split a w]

def J (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
    [IsScalarTower ℝ ℂ B] : B →ₗ[ℝ] B :=
  (Complex.I • LinearMap.id (R := ℂ) (M := B)).restrictScalars ℝ

/-- Choose λ = εi. The argument in fact works for every eigenvalue. -/
def directions (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
    [IsScalarTower ℝ ℂ B] (μ : ℂ) : Submodule ℂ (CVec B) :=
  LinearMap.ker (cMap (J B) - μ • LinearMap.id)

variable {μ : ℂ}

def move (L : B →L[ℂ] B) (D : directions B μ) : directions B μ :=
  ⟨cMap ((L.restrictScalars ℝ).toLinearMap) D.val, by
    let M := cMap ((L.restrictScalars ℝ).toLinearMap)
    have pass : cMap (J B) (M D.val) = M (cMap (J B) D.val) := by
      apply vec_ext
      · change Complex.I • L (vr D.val) = L (Complex.I • vr D.val)
        rw [map_smul]
      · change Complex.I • L (vi D.val) = L (Complex.I • vi D.val)
        rw [map_smul]
    have e := D.property
    change cMap (J B) D.val - μ • D.val = 0 at e
    change cMap (J B) (M D.val) - μ • M D.val = 0
    rw [pass, sub_eq_zero.mp e, map_smul, sub_self]⟩

theorem move_cancel (L M : B →L[ℂ] B) (inv : ∀ b, M (L b) = b)
    (D : directions B μ) : move M (move L D) = D := by
  apply Subtype.ext
  apply vec_ext
  · exact inv (vr D.val)
  · exact inv (vi D.val)

namespace Change

variable (C : Change B V)

omit [IsScalarTower ℝ ℂ B] in
/-- The fiber differential is the restriction of the real differential. -/
theorem vertical {s : B} {z : V} (h : (s,z) ∈ C.Ω) (v : V) :
    fderiv ℝ C.g (s,z) (0,v) = fderiv ℂ (fun w => C.g (s,w)) z v := by
  have G := ((C.reg.contDiffAt (C.o.mem_nhds h)).differentiableAt (by norm_num)).hasFDerivAt
  have F := ((C.fibers s (C.base _ h)).h₁.differentiableAt
    ((openSlice C.o s).mem_nhds h)).hasFDerivAt
  have H := (G.comp z (hasFDerivAt_prodMk_right s z)).unique (F.restrictScalars ℝ)
  exact congrArg (fun L : V →L[ℝ] V => L v) H

omit [IsScalarTower ℝ ℂ B] in
/-- Commuting a real directional derivative with the fiber CR equation.
This is the step allowing *both* complex base directions, although
the change of coordinates need not be holomorphic in the base. -/
theorem directional (s : B) (a : B × V) :
    DifferentiableOn ℂ (fun z => fderiv ℝ C.g (s,z) a) (slice C.Ω s) := by
  intro z hz
  let q := (s,z)
  let A := fderiv ℝ C.g
  have smooth : ContDiffAt ℝ 2 C.g q := C.reg.contDiffAt (C.o.mem_nhds hz)
  have dA : DifferentiableAt ℝ A q :=
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have sym := smooth.isSymmSndFDerivAt (by simp)
  have ev (w : B × V) : HasFDerivAt (fun y => A y w)
      ((ContinuousLinearMap.apply ℝ V w).comp (fderiv ℝ A q)) q :=
    (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp q dA.hasFDerivAt
  have col := (ev a).comp z (hasFDerivAt_prodMk_right s z)
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_complex_of_real col.differentiableAt ?_
  intro v
  have germ : (fun y => A y (0, Complex.I • v)) =ᶠ[𝓝 q]
      Complex.I • (fun y => A y (0,v)) := by
    filter_upwards [C.o.mem_nhds (show q ∈ C.Ω from hz)] with y hy
    change fderiv ℝ C.g (y.1,y.2) (0,Complex.I • v) =
      Complex.I • fderiv ℝ C.g (y.1,y.2) (0,v)
    rw [C.vertical hy, C.vertical hy, map_smul]
  have eq := (ev (0,Complex.I • v)).fderiv.symm.trans
    (germ.fderiv_eq.trans ((ev (0,v)).const_smul Complex.I).fderiv)
  have at_a := congrArg (fun L : (B × V) →L[ℝ] V => L a) eq
  change fderiv ℝ ((fun y => A y a) ∘ Prod.mk s) z (Complex.I • v) =
    Complex.I • fderiv ℝ ((fun y => A y a) ∘ Prod.mk s) z v
  rw [col.fderiv]
  change fderiv ℝ A q (0, Complex.I • v) a = Complex.I • fderiv ℝ A q (0,v) a
  exact (sym (0, Complex.I • v) a).trans
    (at_a.trans (congrArg (fun y => Complex.I • y) (sym a (0,v))))

def F (x : B × V) : B × V := (C.σ x.1, C.g x)

def backward (x : B × V) : B × V := (C.τ x.1, C.k (C.τ x.1) x.2)

/-- Real base partial differential with the fiber coordinate fixed. -/
def ds (s : B) (z : V) := fderiv ℝ (fun b => C.g (b,z)) s

omit [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V] in
theorem ds_apply {s : B} {z : V} (h : (s,z) ∈ C.Ω) (v : B) :
    C.ds s z v = fderiv ℝ C.g (s,z) (v,0) := by
  have G := ((C.reg.contDiffAt (C.o.mem_nhds h)).differentiableAt (by norm_num)).hasFDerivAt
  have H := (G.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s z)).fderiv
  exact congrArg (fun L : B →L[ℝ] V => L v) H

omit [IsScalarTower ℝ ℂ V] in
theorem block {s : B} {z : V} (h : (s,z) ∈ C.Ω) (v : B × V) :
    fderiv ℝ C.F (s,z) v = (fderiv ℂ C.σ s v.1, fderiv ℝ C.g (s,z) v) := by
  have G := ((C.reg.contDiffAt (C.o.mem_nhds h)).differentiableAt (by norm_num)).hasFDerivAt
  have S := (C.iso.h₁.differentiableAt (C.oU.mem_nhds (C.base _ h))).hasFDerivAt
  have H := (((S.restrictScalars ℝ).comp (s,z)
    (ContinuousLinearMap.fst ℝ B V).hasFDerivAt).prodMk G).fderiv
  exact congrArg (fun L : (B × V) →L[ℝ] B × V => L v) H

/-- The real and imaginary components of a vector in the complexified
product are obtained by pairing the corresponding components. -/
def pack (W : CVec B × CVec V) : CVec (B × V) :=
  vec (vr W.1, vr W.2) (vi W.1, vi W.2)

def unpack (W : CVec (B × V)) : CVec B × CVec V :=
  (vec (vr W).1 (vi W).1, vec (vr W).2 (vi W).2)

/-- Compute the full complexified differential before projection. -/
def dF (x : B × V) (W : CVec B × CVec V) : CVec B × CVec V :=
  unpack (cMap (fderiv ℝ C.F x).toLinearMap (pack W))

def baseTerm (s : B) (z : V) (D : directions B μ) : V :=
  p (cMap (C.ds s z).toLinearMap D.val)

theorem baseTerm_hol (s : B) (D : directions B μ) :
    DifferentiableOn ℂ (fun z => C.baseTerm s z D) (slice C.Ω s) := by
  apply ((C.directional s (vr D.val,0)).add
    ((C.directional s (vi D.val,0)).const_smul Complex.I)).congr
  intro z hz
  change C.ds s z (vr D.val) + Complex.I • C.ds s z (vi D.val) = _
  rw [C.ds_apply hz, C.ds_apply hz]
  rfl

theorem ext_formula {s : B} {z : V} (h : (s,z) ∈ C.Ω) (D : directions B μ) (K : CVec V) :
    (C.dF (s,z) (D.val,K)).1 = (move (fderiv ℂ C.σ s) D).val ∧
    p (C.dF (s,z) (D.val,K)).2 =
      C.baseTerm s z D + fderiv ℂ (fun w => C.g (s,w)) z (p K) := by
  have aux (v : B) (w : V) :
      fderiv ℝ C.g (s,z) (v,w) = C.ds s z v + fderiv ℂ (fun y => C.g (s,y)) z w := by
    rw [C.ds_apply h, ← C.vertical h, ← map_add]
    simp
  change (vec (fderiv ℝ C.F (s,z) (vr D.val,vr K)).1
    (fderiv ℝ C.F (s,z) (vi D.val,vi K)).1 = _) ∧
    (fderiv ℝ C.F (s,z) (vr D.val,vr K)).2 +
      Complex.I • (fderiv ℝ C.F (s,z) (vi D.val,vi K)).2 =
      C.ds s z (vr D.val) + Complex.I • C.ds s z (vi D.val) +
        fderiv ℂ (fun w => C.g (s,w)) z (vr K + Complex.I • vi K)
  rw [C.block h, C.block h]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [aux, aux, smul_add, map_add, map_smul]
  abel

/- H is a family of complex-linear lifts. No regularity of the family
is needed for the change-of-chart equivalence. -/
variable (H : B × V → directions B μ →ₗ[ℂ] CVec B × CVec V)

def h (s : B) (z : V) (D : directions B μ) : V := p (H (s,z) D).2

/-- H' is defined by the actual complexified tangent map applied to H
after pulling the base direction back by the inverse base change. -/
def transformed (y : B × V) (D' : directions B μ) : CVec B × CVec V :=
  C.dF (C.backward y) (H (C.backward y) (move (fderiv ℂ C.τ y.1) D'))

def h' (s' : B) (z' : V) (D' : directions B μ) : V := p (C.transformed H (s',z') D').2

theorem formula (lift : ∀ x ∈ C.Ω, ∀ D : directions B μ, (H x D).1 = D.val)
    {s : B} {z : V} (hx : (s,z) ∈ C.Ω) (D : directions B μ) :
    (C.transformed H (C.F (s,z)) (move (fderiv ℂ C.σ s) D)).1 =
        (move (fderiv ℂ C.σ s) D).val ∧
    C.h' H (C.σ s) (C.g (s,z)) (move (fderiv ℂ C.σ s) D) =
      C.baseTerm s z D + fderiv ℂ (fun w => C.g (s,w)) z (h H s z D) := by
  have hs : s ∈ C.U := C.base _ hx
  have e : C.backward (C.F (s,z)) = (s,z) := by
    change (C.τ (C.σ s), C.k (C.τ (C.σ s)) (C.g (s,z))) = (s,z)
    rw [C.iso.left hs, (C.fibers s hs).left (show z ∈ slice C.Ω s from hx)]
  have ed := move_cancel _ _ (C.iso.leftDerivative C.oU C.oU' hs) D
  have eq : C.transformed H (C.F (s,z)) (move (fderiv ℂ C.σ s) D) =
      C.dF (s,z) (D.val,(H (s,z) D).2) := by
    unfold transformed
    rw [e]
    change C.dF (s,z) (H (s,z) (move (fderiv ℂ C.τ (C.σ s)) _)) = _
    rw [ed, ← lift _ hx D]
  change _ ∧ p (C.transformed H (C.F (s,z)) (move (fderiv ℂ C.σ s) D)).2 = _
  rw [eq]
  exact C.ext_formula hx D _

variable [FiniteDimensional ℂ V]

theorem hol_iff (lift : ∀ x ∈ C.Ω, ∀ D : directions B μ, (H x D).1 = D.val) :
    (∀ s ∈ C.U, ∀ D : directions B μ,
      DifferentiableOn ℂ (fun z => h H s z D) (slice C.Ω s)) ↔
    (∀ s' ∈ C.U', ∀ D' : directions B μ,
      DifferentiableOn ℂ (fun z' => C.h' H s' z' D') (slice C.Ω' s')) := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  constructor
  · intro hol t ht D'
    obtain ⟨s,hs,rfl⟩ : ∃ s ∈ C.U, C.σ s = t := ⟨C.τ t,C.iso.toSource ht,C.iso.right ht⟩
    obtain ⟨D,rfl⟩ : ∃ D : directions B μ, move (fderiv ℂ C.σ s) D = D' := by
      refine ⟨move (fderiv ℂ C.τ (C.σ s)) D', ?_⟩
      have d := C.iso.symm.leftDerivative C.oU' C.oU ht
      rw [C.iso.left hs] at d
      exact move_cancel _ _ d D'
    have G := C.fibers s hs
    have j := MultiComplexRegularity.differentiableOn_jacobian (openSlice C.o s) G.h₁
    have rhs := (C.baseTerm_hol s D).add (j.clm_apply (hol s hs D))
    apply (rhs.comp G.h₂ G.toSource).congr
    intro y hy
    have eq := (C.formula H lift (s := s) (z := C.k s y) (G.toSource hy) D).2
    have ky : C.g (s,C.k s y) = y := G.right hy
    rw [ky] at eq
    exact eq
  · intro hol s hs D
    have G := C.fibers s hs
    have hol' := hol (C.σ s) (C.iso.toTarget hs) (move (fderiv ℂ C.σ s) D)
    have diff := (hol'.comp G.h₁ G.toTarget).sub (C.baseTerm_hol s D)
    have j := MultiComplexRegularity.differentiableOn_jacobian
      (openSlice C.o' (C.σ s)) G.h₂
    apply ((j.comp G.h₁ G.toTarget).clm_apply diff).congr
    intro z hz
    change h H s z D = fderiv ℂ (C.k s) (C.g (s,z))
      (C.h' H (C.σ s) (C.g (s,z)) (move (fderiv ℂ C.σ s) D) - C.baseTerm s z D)
    rw [(C.formula H lift (s := s) (z := z) hz D).2, add_sub_cancel_left]
    exact (G.leftDerivative (openSlice C.o s) (openSlice C.o' (C.σ s)) hz _).symm

/-- The complexified base differential restricts to an isomorphism on
the eigenspace, and its inverse is the complexified inverse differential. -/
def moveEquiv {s : B} (hs : s ∈ C.U) (μ : ℂ) : directions B μ ≃ₗ[ℂ] directions B μ where
  toFun := move (fderiv ℂ C.σ s)
  invFun := move (fderiv ℂ C.τ (C.σ s))
  left_inv := move_cancel _ _ (C.iso.leftDerivative C.oU C.oU' hs)
  right_inv := by
    have e := C.iso.symm.leftDerivative C.oU' C.oU (C.iso.toTarget hs)
    rw [C.iso.left hs] at e
    exact move_cancel _ _ e
  map_add' := by
    intro D E
    apply Subtype.ext
    exact map_add (cMap ((fderiv ℂ C.σ s).restrictScalars ℝ).toLinearMap) D.val E.val
  map_smul' := by
    intro a D
    apply Subtype.ext
    exact map_smul (cMap ((fderiv ℂ C.σ s).restrictScalars ℝ).toLinearMap) a D.val

/-- Invariance of fiberwise holomorphic lift coefficients in adapted
coordinates, for either μ = i or μ = -i (indeed for any μ). -/
theorem liftCoefficientsInAdaptedCharts
    (lift : ∀ x ∈ C.Ω, ∀ D : directions B μ, (H x D).1 = D.val) :
    (∀ s z, (s,z) ∈ C.Ω → ∀ D : directions B μ,
       (C.transformed H (C.F (s,z)) (move (fderiv ℂ C.σ s) D)).1 =
           (move (fderiv ℂ C.σ s) D).val ∧
       C.h' H (C.σ s) (C.g (s,z)) (move (fderiv ℂ C.σ s) D) =
         C.baseTerm s z D + fderiv ℂ (fun w => C.g (s,w)) z (h H s z D)) ∧
    ((∀ s ∈ C.U, ∀ D : directions B μ,
        DifferentiableOn ℂ (fun z => h H s z D) (slice C.Ω s)) ↔
      ∀ s' ∈ C.U', ∀ D' : directions B μ,
        DifferentiableOn ℂ (fun z' => C.h' H s' z' D') (slice C.Ω' s')) :=
  ⟨fun _ _ hx D => C.formula H lift hx D, C.hol_iff H lift⟩

end Change
end NzLean.AdaptedLifts
