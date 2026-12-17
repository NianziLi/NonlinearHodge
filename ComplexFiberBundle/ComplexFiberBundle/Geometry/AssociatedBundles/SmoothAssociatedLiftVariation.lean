import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalChartDifferential
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedLiftChartChange
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section

open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.AssociatedLiftChartChange

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.SmoothAssociatedLiftVariation

/- Li–Sheng, arXiv:2602.13838v3, §2, Associated bundles, line 1068.
   This is the horizontal-lift calculation following eq:princ_conn_local
   and the local variation step of Corollary 2.36.
   X denotes the principal total space, B the base, and bundleQ P Y
   the balanced quotient map. Complex tangent models represent (1,0)
   tangent vectors. Smoothness in the base uses real scalars.

   PrincipalConnectionLocalForms, lines 36 and 635, supplies inverse
   conjugation and pullback by the inverse base chart. The identities
   below check their concrete expressions. AssociatedLiftChartChange,
   lines 289 and 485, supplies the parameter derivative of the joint
   holomorphic action and the differential of the associated chart.
   We identify both with their explicit tangent-coordinate expressions. -/

universe u w

def RealSmoothAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (f : E → V) (x : E) : Prop :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  ContDiffAt ℝ ∞ f x

private theorem smoothSum {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : E → V} {x : E} (hf : RealSmoothAt f x) (hg : RealSmoothAt g x) :
    RealSmoothAt (fun t => f t + g t) x := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  change ContDiffAt ℝ ∞ f x at hf
  change ContDiffAt ℝ ∞ g x at hg
  exact hf.add hg

private theorem smoothNegSum {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) {f g : E → V} {x : E}
    (hf : RealSmoothAt f x) (hg : RealSmoothAt g x) :
    RealSmoothAt (fun t => -(L (f t + g t))) x := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  letI : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  let LR : V →L[ℝ] W :=
    { toFun := fun v => L v
      map_add' := fun v w => map_add L v w
      map_smul' := fun r v => by
        change L ((algebraMap ℝ ℂ r) • v) = (algebraMap ℝ ℂ r) • L v
        exact map_smul L _ _
      cont := L.continuous }
  change ContDiffAt ℝ ∞ f x at hf
  change ContDiffAt ℝ ∞ g x at hg
  have hL : ContDiffAt ℝ ∞ LR (f x + g x) := LR.contDiff.contDiffAt
  exact (hL.comp x (hf.add hg)).neg

private theorem pairD (S M N : ComplexManifold.{u})
    {f : S.carrier → M.carrier} {g : S.carrier → N.carrier} {s : S.carrier}
    (hf : MDifferentiableAt (MI S) (MI M) f s)
    (hg : MDifferentiableAt (MI S) (MI N) g s) :
    MDifferentiableAt (MI S) ((MI M).prod (MI N))
      (fun t => (f t, g t)) s ∧
    ∀ v : S.model, td (MI S) ((MI M).prod (MI N))
      (fun t => (f t, g t)) s v = (modelD S M f s v, modelD S N g s v) := by
  have hp := hf.prodMk hg
  refine ⟨hp, ?_⟩
  let e := chartAt S.model s
  let a : S.model → M.model := fun z => (chartAt M.model (f s)) (f (e.symm z))
  let b : S.model → N.model := fun z => (chartAt N.model (g s)) (g (e.symm z))
  have ha := hf.hasMFDerivAt.2
  have hb := hg.hasMFDerivAt.2
  have hab := hp.hasMFDerivAt.2
  change HasFDerivWithinAt a (_ : TLin S M)
    (Set.range (id : S.model → S.model)) (e s) at ha
  change HasFDerivWithinAt b (_ : TLin S N)
    (Set.range (id : S.model → S.model)) (e s) at hb
  change HasFDerivWithinAt (fun z : S.model => (a z, b z))
    (_ : S.model →L[ℂ] (M.model × N.model))
    (Set.range (id : S.model → S.model)) (e s) at hab
  rw [Set.range_id, hasFDerivWithinAt_univ] at ha hb hab
  intro v
  exact congrArg (fun L : S.model →L[ℂ] (M.model × N.model) => L v)
    (hab.unique (ha.prodMk hb))

private theorem constD (S M : ComplexManifold.{u}) (s : S.carrier) (m : M.carrier) :
    MDifferentiableAt (MI S) (MI M) (fun _ : S.carrier => m) s ∧
    ∀ v : S.model, modelD S M (fun _ => m) s v = 0 := by
  have h : MDifferentiableAt (MI S) (MI M) (fun _ : S.carrier => m) s := by
    apply mdifferentiableAt_const
  refine ⟨h, ?_⟩
  have hd := h.hasMFDerivAt.2
  change HasFDerivWithinAt (fun _ : S.model => (chartAt M.model m) m)
    (_ : TLin S M) (Set.range (id : S.model → S.model))
    ((chartAt S.model s) s) at hd
  rw [Set.range_id, hasFDerivWithinAt_univ] at hd
  have hz : HasFDerivAt (fun _ : S.model => (chartAt M.model m) m)
      (0 : TLin S M) ((chartAt S.model s) s) := by
    apply hasFDerivAt_const
  intro v
  exact congrArg (fun L : TLin S M => L v) (hd.unique hz)

private theorem splitTangent {E V : Type*} [AddCommGroup E] [AddCommGroup V]
    (v : E) (z : V) :
    ((v, -z) : E × V) = ((v, 0) : E × V) - ((0, z) : E × V) :=
  Prod.ext (sub_zero v).symm (zero_sub z).symm

section Coefficients

variable (B G Y : ComplexManifold.{u}) [Group G.carrier]
  [MulAction G.carrier Y.carrier]

/-- The vertical coefficient as a complex-linear map on the base tangent. -/
def coefficient (a b : TLin B G) (y : Y.carrier) : TLin B Y :=
  -((rho G Y y).comp (a + b))

/-- Express the vector at a varying point of Y in the fixed chart centered at y. -/
def fiberExpression (a b : TLin B G) (y : Y.carrier) (z : Y.model) : TLin B Y :=
  let c := chartAt Y.model y
  (td (MI Y) (MI Y) c (c.symm z)).comp
    (coefficient B G Y a b (c.symm z))

/-- The imported parameter-derivative theorem differentiates the joint
    chart expression (z,t) ↦ c(k⁻¹(t) • c⁻¹(z)) in t at k(1).
    Here we check explicitly that its framed derivative is dc composed
    with the differential of the positive orbit map at the identity. -/
private theorem fiberHol (H : HolomorphicAction G Y) (a b : TLin B G)
    (y : Y.carrier) :
    DifferentiableAt ℂ (fiberExpression B G Y a b y) ((chartAt Y.model y) y) := by
  let c := chartAt Y.model y
  let R : Y.model → TLin G Y := fun z =>
    (td (MI Y) (MI Y) c (c.symm z)).comp
      (td (MI G) (MI Y) (fun g : G.carrier => g • c.symm z) 1)
  have frame : R = framedRho G Y y := by
    funext z
    apply ContinuousLinearMap.ext
    intro ξ
    rfl
  have hR : DifferentiableAt ℂ R (c y) := by
    rw [frame]
    exact framedRho_hol H y
  have e : fiberExpression B G Y a b y =
      fun z => -((R z).comp (a + b)) := by
    rw [frame]
    funext z
    apply ContinuousLinearMap.ext
    intro v
    change td (MI Y) (MI Y) c (c.symm z)
        (-(rho G Y (c.symm z) ((a + b) v))) =
      -(td (MI Y) (MI Y) c (c.symm z) (rho G Y (c.symm z) ((a + b) v)))
    exact map_neg _ _
  rw [e]
  let T : TLin G Y →L[ℂ] TLin B Y :=
    (ContinuousLinearMap.compL ℂ B.model G.model Y.model).flip (a + b)
  have ht : DifferentiableAt ℂ T (R (c y)) := T.differentiableAt
  exact (ht.comp (c y) hR).neg

end Coefficients

section Geometry

variable {X B G : ComplexManifold.{u}} [Group G.carrier]

/-- The fundamental vector of the right principal action. -/
def verticalGenerator (P : PrincipalGeometry X B G) (p : X.carrier) : TLin G X :=
  modelD G X (fun k : G.carrier => (P.right k).toFun p) 1

/-- The vertical projection defined by the connection fixes every vertical vector. -/
def VerticalIdentity (P : PrincipalGeometry X B G) (A : X.carrier → TLin X G) : Prop :=
  ∀ (p : X.carrier) (v : X.model), modelD X B P.projection.toFun p v = 0 →
    verticalGenerator P p (A p v) = v

def Horizontal (P : PrincipalGeometry X B G) (A : X.carrier → TLin X G)
    (p : X.carrier) (u : B.model) (v : X.model) : Prop :=
  modelD X B P.projection.toFun p v = u ∧ A p v = 0

/-- Existence and uniqueness of the solution of these two equations are
    proved below on every principal trivializing domain. -/
def hLift (P : PrincipalGeometry X B G) (A : X.carrier → TLin X G)
    (p : X.carrier) (u : B.model) : X.model :=
  @Classical.epsilon X.model ⟨0⟩ (Horizontal P A p u)

def quotientBase (P : PrincipalGeometry X B G) (Y : ComplexManifold.{u})
    [MulAction G.carrier Y.carrier] : Quot (balanced P Y) → B.carrier :=
  Quot.lift (fun z : X.carrier × Y.carrier => P.projection.toFun z.1) (by
    intro p z h
    obtain ⟨k, hk, _⟩ := h
    rw [hk, P.right_over])

variable {ι : Type w} {P : PrincipalGeometry X B G} (F : PrincipalAtlas P ι)

/-- The holomorphic local section of the arbitrary principal trivialization. -/
def localSection (i : ι) (s : B.carrier) : X.carrier := F.point i (s, 1)

/-- Pullback of a Lie-algebra-valued one-form by the local section. -/
def onSection (A : X.carrier → TLin X G) (i : ι) (s : F.U i) : TLin B G :=
  (A (localSection F i s.val)).comp (modelD B X (localSection F i) s.val)

/-- Pullback by the whole principal product chart. -/
def onProduct (A : X.carrier → TLin X G) (i : ι) (s : F.U i) (g : G.carrier) :
    (B.model × G.model) →L[ℂ] G.model :=
  (A (F.point i (s.val, g))).comp
    (td ((MI B).prod (MI G)) (MI X) (F.point i) (s.val, g))

/-- Right translation sends (s,g) to (s,gk). The equivariance law uses
    the differential of t ↦ k⁻¹tk at 1, namely Ad(k⁻¹). -/
def RightLaw (A : X.carrier → TLin X G) : Prop :=
  ∀ (i : ι) (s : F.U i) (g k : G.carrier) (u : B.model) (w : G.model),
    onProduct F A i s (g * k) (u, modelD G G (fun t => t * k) g w) =
      modelD G G (fun t : G.carrier => k⁻¹ * (t * k)) 1
        (onProduct F A i s g (u, w))

/- The imported base expression pulls back by c⁻¹ at the varying coordinate z.
   Its extension by zero is only used outside the principal chart domain. -/
open scoped Classical in
private theorem baseValue (i : ι) (s : F.U i) (a : F.U i → TLin B G)
    (z : B.model) :
    F.baseExpr i s.val a z =
      if h : (chartAt B.model s.val).symm z ∈ F.U i then
        (a ⟨(chartAt B.model s.val).symm z, h⟩).comp
          (mfderiv (MI B) (MI B) (chartAt B.model s.val).symm z)
      else 0 := rfl

/-- Real smoothness of the local representatives of a complex-linear form. -/
def SmoothSections (A : X.carrier → TLin X G) : Prop :=
  ∀ (i : ι) (s : F.U i),
    RealSmoothAt (F.baseExpr i s.val (onSection F A i)) ((chartAt B.model s.val) s.val)

/-- Principal complex connections in the vertical-projection convention. -/
def PrincipalComplexForm (A : X.carrier → TLin X G) : Prop :=
  SmoothSections F A ∧ RightLaw F A ∧ VerticalIdentity P A

/-- The horizontal, adjoint-equivariant form upstairs represents an ad P-valued
    (1,0)-form on the base. Its local representative is onSection. -/
def AdjointForm (α : X.carrier → TLin X G) : Prop :=
  SmoothSections F α ∧ RightLaw F α ∧
    ∀ (p : X.carrier) (v : X.model), modelD X B P.projection.toFun p v = 0 → α p v = 0

private theorem pointAfterChart :
    ∀ (i : ι) (p : X.carrier), P.projection.toFun p ∈ F.U i →
      F.point i (P.projection.toFun p, F.fiber i p) = p := by
  cases F
  assumption

private theorem inDomain (i : ι) (s : F.U i) (g : G.carrier) :
    P.projection.toFun (F.point i (s.val, g)) ∈ F.U i := by
  rw [F.over i (s.val, g) s.property]
  exact s.property

private theorem chartBase (i : ι) (p : X.carrier)
    (hp : P.projection.toFun p ∈ F.U i) (v : X.model) :
    (F.dchart i p v).1 = modelD X B P.projection.toFun p v := by
  have h₁ : ContMDiffAt ((MI B).prod (MI G)) (MI B) ⊤
      (fun z : B.carrier × G.carrier => z.1) (F.chart i p) := contMDiff_fst _
  have h₂ : ContMDiffAt ((MI B).prod (MI G)) (MI G) ⊤
      (fun z : B.carrier × G.carrier => z.2) (F.chart i p) := contMDiff_snd _
  have hb : MDifferentiableAt (MI X) (MI B) P.projection.toFun p :=
    (h₁.mdifferentiableAt (by simp)).comp p (F.holChart i p hp)
  have hg : MDifferentiableAt (MI X) (MI G) (F.fiber i) p :=
    (h₂.mdifferentiableAt (by simp)).comp p (F.holChart i p hp)
  exact congrArg Prod.fst ((pairD X B G hb hg).2 v)

private theorem sectionD (i : ι) (s : F.U i) (u : B.model) :
    modelD B X (localSection F i) s.val u =
      td ((MI B).prod (MI G)) (MI X) (F.point i) (s.val, 1) (u, 0) := by
  let j : B.carrier → B.carrier × G.carrier := fun t => (t, 1)
  have hi : MDifferentiableAt (MI B) (MI B) (id : B.carrier → B.carrier) s.val := by
    apply mdifferentiableAt_id
  have hc := constD B G s.val (1 : G.carrier)
  have h := pairD B B G hi hc.1
  have hj : MDifferentiableAt (MI B) ((MI B).prod (MI G)) j s.val := h.1
  have dj : td (MI B) ((MI B).prod (MI G)) j s.val u = (u, 0) := by
    have e := h.2 u
    rw [modelD_id, hc.2 u] at e
    exact e
  have m : modelD B X (F.point i ∘ j) s.val u =
      td ((MI B).prod (MI G)) (MI X) (F.point i) (j s.val)
        (td (MI B) ((MI B).prod (MI G)) j s.val u) := by
    unfold modelD
    rw [mfderiv_comp s.val (F.bwd i (j s.val) s.property) hj] <;> rfl
  rw [dj] at m
  exact m

/-- Differentiating σ(s)k identifies fundamental vectors with the second
    tangent summand in both directions of the principal chart. -/
private theorem orbitD (i : ι) (s : F.U i) (ξ : G.model) :
    verticalGenerator P (localSection F i s.val) ξ =
      td ((MI B).prod (MI G)) (MI X) (F.point i) (s.val, 1) (0, ξ) ∧
    F.dchart i (localSection F i s.val)
      (verticalGenerator P (localSection F i s.val) ξ) = (0, ξ) := by
  let j : G.carrier → B.carrier × G.carrier := fun k => (s.val, k)
  have hi : MDifferentiableAt (MI G) (MI G) (id : G.carrier → G.carrier) 1 := by
    apply mdifferentiableAt_id
  have hc := constD G B (1 : G.carrier) s.val
  have h := pairD G B G hc.1 hi
  have hj : MDifferentiableAt (MI G) ((MI B).prod (MI G)) j 1 := h.1
  have dj : td (MI G) ((MI B).prod (MI G)) j 1 ξ = (0, ξ) := by
    have e := h.2 ξ
    rw [hc.2 ξ, modelD_id] at e
    exact e
  have hp := inDomain F i s 1
  have ho : (fun k : G.carrier => (P.right k).toFun (localSection F i s.val)) =
      F.point i ∘ j := by
    funext k
    have hk : P.projection.toFun ((P.right k).toFun (F.point i (s.val, 1))) ∈ F.U i := by
      rw [P.right_over]
      exact hp
    have e := pointAfterChart F i _ hk
    rw [P.right_over, F.act i _ hp k, F.over i (s.val, 1) s.property,
      F.fiberPoint i (s.val, 1) s.property, one_mul] at e
    exact e.symm
  unfold verticalGenerator
  rw [ho]
  constructor
  · have m : modelD G X (F.point i ∘ j) 1 ξ =
        td ((MI B).prod (MI G)) (MI X) (F.point i) (j 1)
          (td (MI G) ((MI B).prod (MI G)) j 1 ξ) := by
      unfold modelD
      rw [mfderiv_comp (1 : G.carrier) (F.bwd i (j 1) s.property) hj] <;> rfl
    rw [dj] at m
    exact m
  · have hm : MDifferentiableAt (MI G) (MI X) (F.point i ∘ j) 1 :=
      (F.bwd i (j 1) s.property).comp (1 : G.carrier) hj
    have hchart : MDifferentiableAt (MI X) ((MI B).prod (MI G))
        (F.chart i) ((F.point i ∘ j) 1) := F.holChart i _ hp
    have he : F.chart i ∘ (F.point i ∘ j) = j := by
      funext k
      exact Prod.ext (F.over i (j k) s.property) (F.fiberPoint i (j k) s.property)
    have m : td (MI G) ((MI B).prod (MI G)) (F.chart i ∘ (F.point i ∘ j)) 1 ξ =
        F.dchart i (localSection F i s.val) (modelD G X (F.point i ∘ j) 1 ξ) := by
      unfold td
      rw [mfderiv_comp (1 : G.carrier) hchart hm] <;> rfl
    rw [he, dj] at m
    exact m.symm

private theorem unitVertical {A : X.carrier → TLin X G} (hn : VerticalIdentity P A)
    (i : ι) (s : F.U i) (ξ : G.model) :
    onProduct F A i s 1 (0, ξ) = ξ := by
  let p := localSection F i s.val
  have hp : P.projection.toFun p ∈ F.U i := inDomain F i s 1
  have h := orbitD F i s ξ
  have hd : modelD X B P.projection.toFun p (verticalGenerator P p ξ) = 0 :=
    (chartBase F i p hp _).symm.trans (congrArg Prod.fst h.2)
  have e := congrArg (fun v : X.model => (F.dchart i p v).2)
    (hn p (verticalGenerator P p ξ) hd)
  have h' := orbitD F i s (A p (verticalGenerator P p ξ))
  have hv : A p (verticalGenerator P p ξ) = ξ :=
    (congrArg Prod.snd h'.2).symm.trans (e.trans (congrArg Prod.snd h.2))
  exact (congrArg (A p) h.1.symm).trans hv

private theorem productAdd (A α : X.carrier → TLin X G) (i : ι) (s : F.U i)
    (g : G.carrier) (v : B.model × G.model) :
    onProduct F (A + α) i s g v = onProduct F A i s g v + onProduct F α i s g v := rfl

/-- An adjoint-valued form preserves normalization and equivariance when
    added to a principal connection. Pullback also preserves its smoothness. -/
private theorem shiftLaw {A α : X.carrier → TLin X G}
    (hA : PrincipalComplexForm F A) (hα : AdjointForm F α) :
    PrincipalComplexForm F (A + α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i s
    have e : F.baseExpr i s.val (onSection F (A + α) i) =
        fun z => F.baseExpr i s.val (onSection F A i) z +
          F.baseExpr i s.val (onSection F α i) z := by
      funext z
      apply ContinuousLinearMap.ext
      intro v
      by_cases hz : (chartAt B.model s.val).symm z ∈ F.U i
      · simp only [baseValue F i s, dite_eq_left hz] <;> rfl
      · simp only [baseValue F i s, dite_eq_right hz]
        exact congrArg (fun L : TLin B G => L v) (add_zero (0 : TLin B G)).symm
    rw [e]
    exact smoothSum (hA.1 i s) (hα.1 i s)
  · intro i s g k u w
    have hk : modelD G G (fun t : G.carrier => k⁻¹ * (t * k)) 1 = adInv G k := rfl
    rw [productAdd, productAdd, hA.2.1 i s g k u w, hα.2.1 i s g k u w, hk]
    exact (map_add (adInv G k)
      (onProduct F A i s g (u, w)) (onProduct F α i s g (u, w))).symm
  · intro p v hv
    change verticalGenerator P p (A p v + α p v) = v
    rw [hα.2.2 p v hv, add_zero]
    exact hA.2.2 p v hv

/-- Cancel the principal form on the identity section and use right
    equivariance to translate the resulting horizontal vector. -/
private theorem graphZero {A : X.carrier → TLin X G}
    (he : RightLaw F A) (hn : VerticalIdentity P A)
    (i : ι) (s : F.U i) (g : G.carrier) (u : B.model) :
    onProduct F A i s g (u, -(rightTangent G g (onSection F A i s u))) = 0 := by
  let z := onSection F A i s u
  have hb : onProduct F A i s 1 (u, 0) = z :=
    congrArg (A (localSection F i s.val)) (sectionD F i s u).symm
  have hv := unitVertical F hn i s z
  have hzero : onProduct F A i s 1 (u, -z) = 0 := by
    rw [splitTangent u z, map_sub, hb, hv, sub_self]
  have h := he i s 1 g u (-z)
  rw [one_mul, map_neg, hzero] at h
  exact h.trans (map_zero (modelD G G (inverseConjugation G g) 1))

private theorem solution {A : X.carrier → TLin X G}
    (he : RightLaw F A) (hn : VerticalIdentity P A)
    (i : ι) (s : F.U i) (g : G.carrier) (u : B.model) :
    (∀ v : X.model, Horizontal P A (F.point i (s.val, g)) u v ↔
      v = hLift P A (F.point i (s.val, g)) u) ∧
    hLift P A (F.point i (s.val, g)) u = principalLift F i s g (onSection F A i s) u := by
  let p := F.point i (s.val, g)
  let v := principalLift F i s g (onSection F A i s) u
  have hp : P.projection.toFun p ∈ F.U i := inDomain F i s g
  have hv : Horizontal P A p u v := by
    constructor
    · exact (chartBase F i p hp v).symm.trans
        (congrArg Prod.fst (principalLift_chart F i s g (onSection F A i s) u))
    · exact graphZero F he hn i s g u
  have hu : ∀ w : X.model, Horizontal P A p u w → w = v := by
    intro w hw
    have hπ : modelD X B P.projection.toFun p (w - v) = 0 := by
      rw [map_sub, hw.1, hv.1, sub_self]
    have hω : A p (w - v) = 0 := by
      rw [map_sub, hw.2, hv.2, sub_self]
    have h := hn p (w - v) hπ
    rw [hω, map_zero] at h
    exact sub_eq_zero.mp h.symm
  have hc : Horizontal P A p u (hLift P A p u) :=
    Classical.epsilon_spec (show ∃ w, Horizontal P A p u w from ⟨v, hv⟩)
  have eq := hu _ hc
  refine ⟨?_, eq⟩
  intro w
  constructor
  · exact fun hw => (hu w hw).trans eq.symm
  · intro hw
    rw [hw]
    exact hc

private theorem adjustment {A : X.carrier → TLin X G}
    (he : RightLaw F A) (hn : VerticalIdentity P A)
    (i : ι) (s : F.U i) (u : B.model) :
    hLift P A (localSection F i s.val) u =
      modelD B X (localSection F i) s.val u -
        verticalGenerator P (localSection F i s.val) (onSection F A i s u) := by
  refine (solution F he hn i s 1 u).2.trans ?_
  rw [sectionD F i s u, (orbitD F i s (onSection F A i s u)).1]
  let z := onSection F A i s u
  change td ((MI B).prod (MI G)) (MI X) (F.point i) (s.val, 1)
      (u, -(rightTangent G 1 z)) =
    td ((MI B).prod (MI G)) (MI X) (F.point i) (s.val, 1) (u, 0) -
    td ((MI B).prod (MI G)) (MI X) (F.point i) (s.val, 1) (0, z)
  rw [rightAtOne G, splitTangent u z, map_sub]

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

/-- On a neighborhood of the base coordinate, the smooth expression
    really is the vertical coefficient composed with d(c⁻¹) at z. -/
private theorem coefficientChart (A α : X.carrier → TLin X G)
    (i : ι) (s : F.U i) (y : Y.carrier) :
    ∀ᶠ z in 𝓝 ((chartAt B.model s.val) s.val),
      ∃ hz : (chartAt B.model s.val).symm z ∈ F.U i,
        coefficient B G Y (F.baseExpr i s.val (onSection F A i) z)
          (F.baseExpr i s.val (onSection F α i) z) y =
        (coefficient B G Y
          (onSection F A i ⟨(chartAt B.model s.val).symm z, hz⟩)
          (onSection F α i ⟨(chartAt B.model s.val).symm z, hz⟩) y).comp
            (mfderiv (MI B) (MI B) (chartAt B.model s.val).symm z) := by
  let c := chartAt B.model s.val
  have hs : s.val ∈ c.source := mem_chart_source B.model s.val
  have ht : Tendsto c.symm (𝓝 (c s.val)) (𝓝 (c.symm (c s.val))) :=
    c.symm.continuousAt (c.map_source hs)
  rw [c.left_inv hs] at ht
  have hU : ∀ᶠ z in 𝓝 (c s.val), c.symm z ∈ F.U i :=
    ht.eventually (show ∀ᶠ t in 𝓝 s.val, t ∈ F.U i from
      (domain_open F i).mem_nhds s.property)
  filter_upwards [hU] with z hz
  change (chartAt B.model s.val).symm z ∈ F.U i at hz
  refine ⟨hz, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  simp only [baseValue F i s, dite_eq_left hz] <;> rfl

/-- This is the differential of the quotient map in associated product
    coordinates. The value d only extends the chart outside its domain. -/
def induced (A : X.carrier → TLin X G) (i : ι) (d : B.carrier × Y.carrier)
    (p : X.carrier) (y : Y.carrier) (u : B.model) : B.model × Y.model :=
  td ((MI X).prod (MI Y)) ((MI B).prod (MI Y))
    (coordinates F Y i d ∘ bundleQ P Y) (p, y) (hLift P A p u, 0)

/-- Verify the germ of the map differentiated in the associated chart.
    The extension value disappears throughout an open neighborhood. -/
private theorem quotientGerm (i : ι) (p : X.carrier)
    (hp : P.projection.toFun p ∈ F.U i) (y : Y.carrier)
    (d : B.carrier × Y.carrier) :
    (coordinates F Y i d ∘ bundleQ P Y) =ᶠ[𝓝 (p, y)]
      (fun z : X.carrier × Y.carrier =>
        (P.projection.toFun z.1, F.fiber i z.1 • z.2)) := by
  have h₁ : Tendsto (Prod.fst : X.carrier × Y.carrier → X.carrier)
      (𝓝 (p, y)) (𝓝 p) := continuous_fst.continuousAt
  have hc : Tendsto (F.chart i) (𝓝 p) (𝓝 (F.chart i p)) :=
    (F.holChart i p hp).continuousAt
  have hb : Tendsto (Prod.fst : B.carrier × G.carrier → B.carrier)
      (𝓝 (F.chart i p)) (𝓝 (P.projection.toFun p)) := continuous_fst.continuousAt
  have ht : Tendsto (fun z : X.carrier × Y.carrier => P.projection.toFun z.1)
      (𝓝 (p, y)) (𝓝 (P.projection.toFun p)) := hb.comp (hc.comp h₁)
  have hn : ∀ᶠ z in 𝓝 (p, y), P.projection.toFun z.1 ∈ F.U i :=
    ht.eventually (show ∀ᶠ t in 𝓝 (P.projection.toFun p), t ∈ F.U i from
      (domain_open F i).mem_nhds hp)
  refine hn.mono ?_
  rintro ⟨x, z⟩ hx
  exact coordinates_on F Y i d (x, z) hx

/-- Each representative gives the same vector in every associated chart.
    Its first component is the prescribed base vector. The principal
    vector used to construct it is the unique horizontal lift. -/
def ProjectsAndDescends (A : X.carrier → TLin X G) : Prop :=
  ∀ (i : ι) (p : X.carrier), P.projection.toFun p ∈ F.U i →
    ∀ (y : Y.carrier) (u : B.model) (d : B.carrier × Y.carrier),
      (∀ v : X.model, Horizontal P A p u v ↔ v = hLift P A p u) ∧
      ((coordinates F Y i d ∘ bundleQ P Y) =ᶠ[𝓝 (p, y)]
        (fun z : X.carrier × Y.carrier =>
          (P.projection.toFun z.1, F.fiber i z.1 • z.2))) ∧
      (induced F Y A i d p y u).1 = u ∧
      ∀ (p' : X.carrier) (y' : Y.carrier) (d' : B.carrier × Y.carrier),
        bundleQ P Y (p, y) = bundleQ P Y (p', y') →
          induced F Y A i d p y u = induced F Y A i d' p' y' u

/-- Apply the imported differential calculation to the horizontal graph.
    The resulting vertical term is explicitly the orbit differential at 1. -/
private theorem pointFormula (H : HolomorphicAction G Y)
    {A : X.carrier → TLin X G} (he : RightLaw F A) (hn : VerticalIdentity P A)
    (i : ι) (s : F.U i) (g : G.carrier) (y : Y.carrier)
    (u : B.model) (d : B.carrier × Y.carrier) :
    (∀ v : X.model, Horizontal P A (F.point i (s.val, g)) u v ↔
      v = hLift P A (F.point i (s.val, g)) u) ∧
    induced F Y A i d (F.point i (s.val, g)) y u =
      (u, -(rho G Y (g • y) (onSection F A i s u))) := by
  obtain ⟨hu, hv⟩ := solution F he hn i s g u
  refine ⟨hu, ?_⟩
  unfold induced
  rw [hv]
  have hd : td ((MI X).prod (MI Y)) ((MI B).prod (MI Y))
      (coordinates F Y i d ∘ bundleQ P Y) (F.point i (s.val, g), y)
      (principalLift F i s g (onSection F A i s) u, 0) =
      (u, -(td (MI G) (MI Y) (fun k : G.carrier => k • (g • y)) 1
        (onSection F A i s u))) :=
    quotient_of_graph F Y H i s g y d (onSection F A i s) u _
      (principalLift_chart F i s g (onSection F A i s) u)
  exact hd

private theorem representativeFormula (H : HolomorphicAction G Y)
    {A : X.carrier → TLin X G} (he : RightLaw F A) (hn : VerticalIdentity P A)
    (i : ι) (p : X.carrier) (hp : P.projection.toFun p ∈ F.U i)
    (y : Y.carrier) (u : B.model) (d : B.carrier × Y.carrier) :
    (∀ v : X.model, Horizontal P A p u v ↔ v = hLift P A p u) ∧
    induced F Y A i d p y u =
      (u, -(rho G Y (F.fiber i p • y)
        (onSection F A i ⟨P.projection.toFun p, hp⟩ u))) := by
  let s : F.U i := ⟨P.projection.toFun p, hp⟩
  have e := pointFormula F Y H he hn i s (F.fiber i p) y u d
  have hpoint : F.point i (s.val, F.fiber i p) = p := pointAfterChart F i p hp
  rw [hpoint] at e
  exact e

private theorem descent (H : HolomorphicAction G Y) {A : X.carrier → TLin X G}
    (he : RightLaw F A) (hn : VerticalIdentity P A) : ProjectsAndDescends F Y A := by
  intro i p hp y u d
  have h := representativeFormula F Y H he hn i p hp y u d
  refine ⟨h.1, quotientGerm F Y i p hp y d, congrArg Prod.fst h.2, ?_⟩
  intro p' y' d' hq
  have hb : P.projection.toFun p = P.projection.toFun p' :=
    congrArg (quotientBase P Y) hq
  have hp' : P.projection.toFun p' ∈ F.U i := by
    rw [← hb]
    exact hp
  have hc := congrArg (coordinates F Y i d) hq
  rw [coordinates_on F Y i d (p, y) hp, coordinates_on F Y i d (p', y') hp'] at hc
  have hy : F.fiber i p • y = F.fiber i p' • y' := congrArg Prod.snd hc
  have hs : (⟨P.projection.toFun p, hp⟩ : F.U i) =
      ⟨P.projection.toFun p', hp'⟩ := Subtype.ext hb
  rw [h.2, (representativeFormula F Y H he hn i p' hp' y' u d').2, hy, hs]

/-- Local variation of the induced smooth horizontal lift.
    The action is jointly holomorphic. Both the original and translated
    connections descend through the balanced quotient and project to u.
    At the section the fundamental vertical vector is subtracted, giving
    the sign −ρ_y(a(u)+α_σ(u)) for the positive orbit convention.
    The final assertions express smoothness in actual inverse base chart
    coordinates, holomorphic dependence on the fiber, and complex linearity.
    This supplies the local step of Corollary 2.36. -/
theorem horizontalLiftVariation
    (hact : ContMDiff ((MI Y).prod (MI G)) (MI Y) ⊤
      (fun q : Y.carrier × G.carrier => q.2 • q.1))
    {A α : X.carrier → TLin X G} (hA : PrincipalComplexForm F A)
    (hα : AdjointForm F α) :
    (∀ (p : X.carrier) (g : G.carrier) (y : Y.carrier),
      bundleQ P Y ((P.right g).toFun p, y) = bundleQ P Y (p, g • y)) ∧
    PrincipalComplexForm F (A + α) ∧
    ProjectsAndDescends F Y A ∧
    ProjectsAndDescends F Y (A + α) ∧
    (∀ (i : ι) (s : F.U i) (u : B.model),
      hLift P (A + α) (localSection F i s.val) u =
        modelD B X (localSection F i) s.val u -
        verticalGenerator P (localSection F i s.val)
          (onSection F A i s u + onSection F α i s u)) ∧
    (∀ (i : ι) (s : F.U i) (y : Y.carrier) (u : B.model)
        (d : B.carrier × Y.carrier),
      induced F Y (A + α) i d (localSection F i s.val) y u =
        (u, -(rho G Y y (onSection F A i s u + onSection F α i s u)))) ∧
    (∀ (i : ι) (s : F.U i) (y : Y.carrier),
      let a := onSection F A i s
      let b := onSection F α i s
      let C := coefficient B G Y a b y
      let c := chartAt B.model s.val
      let D := fun z : B.model => coefficient B G Y
        (F.baseExpr i s.val (onSection F A i) z)
        (F.baseExpr i s.val (onSection F α i) z) y
      RealSmoothAt D (c s.val) ∧
      (∀ᶠ z in 𝓝 (c s.val), ∃ hz : c.symm z ∈ F.U i,
        D z = (coefficient B G Y (onSection F A i ⟨c.symm z, hz⟩)
          (onSection F α i ⟨c.symm z, hz⟩) y).comp
            (mfderiv (MI B) (MI B) c.symm z)) ∧
      DifferentiableAt ℂ (fiberExpression B G Y a b y) ((chartAt Y.model y) y) ∧
      ∀ (r : ℂ) (u v : B.model), C (r • u + v) = r • C u + C v) := by
  have H : HolomorphicAction G Y := hact
  have hshift := shiftLaw F hA hα
  have he := hshift.2.1
  have hn := hshift.2.2
  refine ⟨?_, hshift, descent F Y H hA.2.1 hA.2.2,
    descent F Y H he hn, ?_, ?_, ?_⟩
  · intro p g y
    exact (Quot.sound (show balanced P Y (p, g • y) ((P.right g).toFun p, y)
      from ⟨g, rfl, rfl⟩)).symm
  · intro i s u
    exact adjustment F he hn i s u
  · intro i s y u d
    have e := (pointFormula F Y H he hn i s 1 y u d).2
    rw [one_smul] at e
    exact e
  · intro i s y
    refine ⟨?_, coefficientChart F Y A α i s y,
      fiberHol B G Y H (onSection F A i s) (onSection F α i s) y, ?_⟩
    · exact smoothNegSum
        (ContinuousLinearMap.compL ℂ B.model G.model Y.model (rho G Y y))
        (hA.1 i s) (hα.1 i s)
    · intro r u v
      rw [map_add, map_smul]

end Geometry

end NzLean.ComplexGeometry.SmoothAssociatedLiftVariation

end