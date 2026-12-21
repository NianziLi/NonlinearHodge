import NonlinearBKNMorphism.Geometry.HiggsBundles.AssociatedHiggsFrameLaws

noncomputable section
open Filter
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle
open NzLean.DifferentialGeometry.Lemma232
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000
namespace NzLean.NonlinearHarmonicMetrics.Lemma54
universe u
section Bundle
variable {S G : ComplexManifold.{u}} {P E : Type u} [Group G.carrier]
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P]
  (D : Principal S G P E)

/-- A smooth principal Dolbeault operator in principal frames. The
antilinear potentials specify the horizontal lifts, with right-invariant
vertical components. The overlap law is pushforward of these lifts. -/
structure PrincipalDolbeault (C : PrincipalCover D) where
  B : S.carrier → S.carrier → S.model →L[ℝ] G.model
  anti : ∀ i s, s ∈ (C i).dom → ∀ u,
    B i s (Complex.I • u) = -(Complex.I • B i s u)
  smooth : ∀ i s, s ∈ (C i).dom → ∀ u,
    ContDiffAt ℝ ∞ (form01 S G B i s u) 0
  glue : ∀ i j s, s ∈ (C i).dom → s ∈ (C j).dom → ∀ u,
    Carries (frameChange D C i j s) u
      (regularLift S G (form01 S G B j s u))
      (regularLift S G (form01 S G B i s u))

/-- Smooth adjoint-valued (1,0) covectors in the same frames. Their
invariant vertical lifts have zero base component, giving the
homogeneous transition law. No Higgs equation is assumed. -/
structure AdjointHiggsField (C : PrincipalCover D) where
  T : S.carrier → S.carrier → S.model →L[ℂ] G.model
  smooth : ∀ i s, s ∈ (C i).dom → ∀ u,
    ContDiffAt ℝ ∞ (form10 S G T i s u) 0
  glue : ∀ i j s, s ∈ (C i).dom → s ∈ (C j).dom → ∀ u,
    Carries (frameChange D C i j s) (0 : S.model)
      (regularLift S G (form10 S G T j s u))
      (regularLift S G (form10 S G T i s u))

/-- In gauge potentials the first-order lift law gives
B_i = Ad(t) B_j - (dbar t)t⁻¹. -/
lemma coefficient_change (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (i j s : S.carrier) (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom)
    (r : S.model) (f g : S.model → G.model)
    (h : Carries (frameChange D C i j s) r (regularLift S G f) (regularLift S G g)) :
    g 0 = adjointD G (transition D C i j s) (f 0) -
      delta false (fun x : S.model => frameChange D C i j s (x,0)) 0 r := by
  have e := carries_center (frameChange_zero D C i j s hi hj) h
  have dk := (frameChange_smooth D C i j s hi hj).differentiableAt (by decide)
  have dv := frameChange_vertical D hG C i j s hi hj
  rw [along_formula dk dv, frameChange_fiber D C i j s hi hj] at e
  change tau (actionAt G G (1 : G.carrier)) 0 (g 0) =
    delta false (fun x : S.model => frameChange D C i j s (x,0)) 0 r +
      adjointD G (transition D C i j s)
        (tau (actionAt G G (1 : G.carrier)) 0 (f 0)) at e
  rw [tau_one G hG (g 0), tau_one G hG (f 0), map_neg] at e
  calc
    g 0 = -(-(g 0)) := (neg_neg _).symm
    _ = _ := by rw [e]; abel

lemma dolbeault_change (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (i j s : S.carrier)
    (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) (u : S.model) :
    form01 S G A.B i s u 0 =
      adjointD G (transition D C i j s) (form01 S G A.B j s u 0) -
        delta false (fun x : S.model => frameChange D C i j s (x,0)) 0 u :=
  coefficient_change D hG C i j s hi hj u _ _ (A.glue i j s hi hj u)

lemma higgs_change (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (θ : AdjointHiggsField D C) (i j s : S.carrier)
    (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom) (u : S.model) :
    form10 S G θ.T i s u 0 =
      adjointD G (transition D C i j s) (form10 S G θ.T j s u 0) := by
  have e := coefficient_change D hG C i j s hi hj 0 _ _ (θ.glue i j s hi hj u)
  rw [delta_zero_direction, sub_zero] at e
  exact e

/-- Covariance of all three principal terms on every overlap. Apply
the commutator calculation to two antiholomorphic lifts, one lift and
one vertical field, and finally two vertical fields. -/
lemma principal_covariance (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (i j s : S.carrier) (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom)
    (u v : S.model) :
    principalValue S G (form01 S G A.B i s) (form10 S G θ.T i s) u v =
      adjointD G (transition D C i j s)
        (principalValue S G (form01 S G A.B j s) (form10 S G θ.T j s) u v) := by
  let K := frameChange D C i j s
  let J := adjointD G (transition D C i j s)
  let B := form01 S G A.B
  let T := form10 S G θ.T
  have k0 : K 0 = 0 := frameChange_zero D C i j s hi hj
  have dk : ContDiffAt ℝ 2 K 0 := frameChange_smooth D C i j s hi hj
  have dj : ∀ a : G.model, fderiv ℝ K 0 (0,a) = J a :=
    frameChange_adjoint D hG C i j s hi hj
  have db (l : S.carrier) (hl : s ∈ (C l).dom) (w : S.model) :
      DifferentiableAt ℝ (B l s w) 0 :=
    (A.smooth l s hl w).differentiableAt (by simp)
  have dt (l : S.carrier) (hl : s ∈ (C l).dom) (w : S.model) :
      DifferentiableAt ℝ (T l s w) 0 :=
    (θ.smooth l s hl w).differentiableAt (by simp)
  have h02 : principal02 S G (B i s) u v = J (principal02 S G (B j s) u v) :=
    principalPair_change S G hG K J k0 dk dj u v
      (db j hj u) (db j hj v) (db i hi u) (db i hi v)
      (A.glue i j s hi hj u) (A.glue i j s hi hj v)
  have h11 (r t : S.model) :
      principal11 S G (B i s) (T i s) r t =
        J (principal11 S G (B j s) (T j s) r t) := by
    have e := principalPair_change S G hG K J k0 dk dj t 0
      (db j hj t) (dt j hj r) (db i hi t) (dt i hi r)
      (A.glue i j s hi hj t) (θ.glue i j s hi hj r)
    simp only [principalPair, delta_zero_direction, sub_zero] at e
    unfold principal11
    rw [e, map_neg]
  have h20 : algebraBracket (unitProduct G) (T i s u 0) (T i s v 0) =
      J (algebraBracket (unitProduct G) (T j s u 0) (T j s v 0)) := by
    have e := principalPair_change S G hG K J k0 dk dj 0 0
      (dt j hj u) (dt j hj v) (dt i hi u) (dt i hi v)
      (θ.glue i j s hi hj u) (θ.glue i j s hi hj v)
    simpa only [principalPair, delta_zero_direction, sub_zero, zero_add] using e
  change principalValue S G (B i s) (T i s) u v =
    J (principalValue S G (B j s) (T j s) u v)
  unfold principalValue
  rw [half_exterior G (T i s u 0) (T i s v 0),
    half_exterior G (T j s u 0) (T j s v 0), h02, h11 u v, h11 v u, h20]
  simp only [map_add, map_sub]

abbrev FramePoint (s : S.carrier) := {p : P // D.proj p = s}

def gaugeFrameAt (C : PrincipalCover D) (i s : S.carrier) (hs : s ∈ (C i).dom) :
    FramePoint D s :=
  ⟨(C i).sec s, (C i).over s hs⟩

/-- The relation [pg,b] = [p,Ad(g)b] in the adjoint fiber. -/
def adjointRelation (s : S.carrier) (a b : FramePoint D s × G.model) : Prop :=
  ∃ g : G.carrier, b.1.val = D.right a.1.val g ∧ a.2 = adjointD G g b.2

abbrev AdjointFiber (s : S.carrier) := Quot (adjointRelation D s)

def principalInGauge (C : PrincipalCover D) (A : PrincipalDolbeault D C)
    (θ : AdjointHiggsField D C) (i s : S.carrier) (hs : s ∈ (C i).dom)
    (u v : S.model) : AdjointFiber D s :=
  Quot.mk (adjointRelation D s) (gaugeFrameAt D C i s hs,
    principalValue S G (form01 S G A.B i s) (form10 S G θ.T i s) u v)

lemma principal_overlap (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (i j s : S.carrier) (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom)
    (u v : S.model) :
    principalInGauge D C A θ i s hi u v = principalInGauge D C A θ j s hj u v := by
  unfold principalInGauge
  apply Quot.sound
  exact ⟨transition D C i j s, (transition_spec D C i j s hi hj).symm,
    principal_covariance D hG C A θ i j s hi hj u v⟩

lemma principal_descent (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (s : S.carrier) (u v : S.model) :
    ∃! z : AdjointFiber D s, ∀ i (hi : s ∈ (C i).dom),
      principalInGauge D C A θ i s hi u v = z := by
  refine ⟨principalInGauge D C A θ s s (C s).mem u v, ?_, ?_⟩
  · intro i hi
    exact principal_overlap D hG C A θ i s s hi (C s).mem u v
  · intro z hz
    exact (hz s (C s).mem).symm

/-- The unique adjoint-valued form represented by the principal
pseudo-curvature formula in every chart of the cover. -/
def principalPseudoCurvature (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (s : S.carrier) (u v : S.model) : AdjointFiber D s :=
  Classical.choose (principal_descent D hG C A θ s u v).exists

lemma principal_representative (hG : HolomorphicProduct G) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (i s : S.carrier) (hi : s ∈ (C i).dom) (u v : S.model) :
    principalInGauge D C A θ i s hi u v = principalPseudoCurvature D hG C A θ s u v :=
  (Classical.choose_spec (principal_descent D hG C A θ s u v).exists) i hi

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

lemma right_q (p : P) (g : G.carrier) (y : Y.carrier) :
    q D Y (D.right p g) y = q D Y p (g • y) := by
  change Quotient.mk (orbit D Y) (D.right p g,y) = Quotient.mk (orbit D Y) (p,g • y)
  symm
  apply Quotient.sound
  exact ⟨g,rfl,rfl⟩

lemma in_center_frame (C : PrincipalCover D) (s : S.carrier) (p : P)
    (hp : D.proj p = s) (y : Y.carrier) :
    q D Y p y = q D Y ((C s).sec s) ((C s).coord p • y) := by
  have k := right_q D Y ((C s).sec s) ((C s).coord p) y
  rw [frame_recover D C s s (C s).mem p hp] at k
  exact k

lemma coordinate_exists (C : PrincipalCover D) (s : S.carrier) (x : Fiber D Y s)
    (p : FramePoint D s) : ∃ y : Y.carrier, q D Y p.val y = x.val := by
  rcases x with ⟨x,hx⟩
  obtain ⟨⟨r,y⟩,rfl⟩ := Quotient.exists_rep x
  change D.proj r = s at hx
  change ∃ z : Y.carrier, q D Y p.val z = q D Y r y
  refine ⟨((C s).coord p.val)⁻¹ • ((C s).coord r • y), ?_⟩
  rw [in_center_frame D Y C s p.val p.property,
    in_center_frame D Y C s r hx, smul_inv_smul]

lemma coordinate_unique (C : PrincipalCover D) (s : S.carrier) (p : FramePoint D s)
    {y z : Y.carrier} (e : q D Y p.val y = q D Y p.val z) : y = z := by
  change Quotient.mk (orbit D Y) (p.val,y) = Quotient.mk (orbit D Y) (p.val,z) at e
  obtain ⟨g,hg,hy⟩ := Quotient.exact e
  have fix : D.right p.val g = p.val := hg
  have hm : D.proj p.val ∈ (C s).dom := by
    rw [p.property]
    exact (C s).mem
  have r := coord_right D C s p.val hm g
  rw [fix] at r
  have eg : g = 1 := mul_left_cancel (r.symm.trans (mul_one _).symm)
  subst g
  have ey : y = (1 : G.carrier) • z := Eq.symm hy
  simpa only [one_smul] using ey

def fiberCoordinate (C : PrincipalCover D) (s : S.carrier) (x : Fiber D Y s)
    (p : FramePoint D s) : Y.carrier :=
  Classical.choose (coordinate_exists D Y C s x p)

lemma coordinate_spec (C : PrincipalCover D) (s : S.carrier) (x : Fiber D Y s)
    (p : FramePoint D s) :
    q D Y p.val (fiberCoordinate D Y C s x p) = x.val :=
  Classical.choose_spec (coordinate_exists D Y C s x p)

lemma coordinate_change (C : PrincipalCover D) (s : S.carrier) (x : Fiber D Y s)
    (p r : FramePoint D s) (g : G.carrier) (hr : r.val = D.right p.val g) :
    fiberCoordinate D Y C s x p = g • fiberCoordinate D Y C s x r := by
  apply coordinate_unique D Y C s p
  rw [coordinate_spec, ← right_q D Y p.val g, ← hr, coordinate_spec]

/-- Representatives of a vertical tangent vector at a specified point
of the associated quotient fiber. -/
structure VerticalRepresentative (s : S.carrier) (x : Fiber D Y s) where
  frame : FramePoint D s
  y : Y.carrier
  represents : q D Y frame.val y = x.val
  tangent : Y.model

/-- Differentiate the change of coordinates [pg,y] = [p,g · y]. -/
def verticalRelation (s : S.carrier) (x : Fiber D Y s)
    (a b : VerticalRepresentative D Y s x) : Prop :=
  ∃ g : G.carrier, b.frame.val = D.right a.frame.val g ∧
    a.y = g • b.y ∧ a.tangent = fiberD G Y g b.y b.tangent

abbrev VerticalAt (s : S.carrier) (x : Fiber D Y s) :=
  Quot (verticalRelation D Y s x)

def verticalIn (C : PrincipalCover D) (s : S.carrier) (x : Fiber D Y s)
    (p : FramePoint D s) (v : Y.model) : VerticalAt D Y s x :=
  Quot.mk (verticalRelation D Y s x)
    ⟨p, fiberCoordinate D Y C s x p, coordinate_spec D Y C s x p, v⟩

def tauRepresentative (C : PrincipalCover D) (s : S.carrier) (x : Fiber D Y s)
    (a : FramePoint D s × G.model) : VerticalAt D Y s x :=
  verticalIn D Y C s x a.1
    (tau (actionAt G Y (fiberCoordinate D Y C s x a.1)) 0 a.2)

lemma tau_compatible (C : PrincipalCover D) (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (s : S.carrier) (x : Fiber D Y s)
    (a b : FramePoint D s × G.model) (h : adjointRelation D s a b) :
    tauRepresentative D Y C s x a = tauRepresentative D Y C s x b := by
  obtain ⟨g,hp,ha⟩ := h
  have hy := coordinate_change D Y C s x a.1 b.1 g hp
  unfold tauRepresentative verticalIn
  apply Quot.sound
  refine ⟨g,hp,hy,?_⟩
  change tau (actionAt G Y (fiberCoordinate D Y C s x a.1)) 0 a.2 =
    fiberD G Y g (fiberCoordinate D Y C s x b.1)
      (tau (actionAt G Y (fiberCoordinate D Y C s x b.1)) 0 b.2)
  rw [ha, hy]
  exact (tau_transforms G Y hG hY g (fiberCoordinate D Y C s x b.1) b.2).symm

/-- The infinitesimal action descends from representatives to the
adjoint fiber and the vertical tangent fiber. -/
def tauAtPoint (C : PrincipalCover D) (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (s : S.carrier) (x : Fiber D Y s) :
    AdjointFiber D s → VerticalAt D Y s x :=
  Quot.lift (tauRepresentative D Y C s x) (tau_compatible D Y C hG hY s x)

def tauTwoForm (C : PrincipalCover D) (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y)
    (R : (s : S.carrier) → S.model → S.model → AdjointFiber D s)
    (s : S.carrier) (x : Fiber D Y s) (u v : S.model) : VerticalAt D Y s x :=
  tauAtPoint D Y C hG hY s x (R s u v)

/-- Local coefficients of D'' = dbar_f + τ(θ). The quotient identity
right_q and the differential computation regular_projects identify
these with the images of the invariant principal lifts. -/
def inducedOperator (C : PrincipalCover D) (A : PrincipalDolbeault D C)
    (θ : AdjointHiggsField D C) (i s : S.carrier) (hs : s ∈ (C i).dom)
    (x : Fiber D Y s) : FiberCoefficients S Y × FiberCoefficients S Y :=
  let y := fiberCoordinate D Y C s x (gaugeFrameAt D C i s hs)
  (inducedFamily S G Y y (form01 S G A.B i s),
    inducedFamily S G Y y (form10 S G θ.T i s))

variable [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]

/-- Evaluate the three fiber pseudo-curvature expressions directly
on the coefficients of the induced operator. -/
def associatedInGauge (C : PrincipalCover D) (A : PrincipalDolbeault D C)
    (θ : AdjointHiggsField D C) (i s : S.carrier) (hs : s ∈ (C i).dom)
    (x : Fiber D Y s) (u v : S.model) : VerticalAt D Y s x :=
  let op := inducedOperator D Y C A θ i s hs x
  verticalIn D Y C s x (gaugeFrameAt D C i s hs) (fiberValue S Y op.1 op.2 u v)

lemma comparison_in_gauge (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (i s : S.carrier) (hs : s ∈ (C i).dom) (x : Fiber D Y s) (u v : S.model) :
    associatedInGauge D Y C A θ i s hs x u v =
      tauAtPoint D Y C hG hY s x (principalInGauge D C A θ i s hs u v) := by
  let p := gaugeFrameAt D C i s hs
  let y := fiberCoordinate D Y C s x p
  have dB (w : S.model) : DifferentiableAt ℝ (form01 S G A.B i s w) 0 :=
    (A.smooth i s hs w).differentiableAt (by simp)
  have dT (w : S.model) : DifferentiableAt ℝ (form10 S G θ.T i s w) 0 :=
    (θ.smooth i s hs w).differentiableAt (by simp)
  exact congrArg (verticalIn D Y C s x p)
    (local_comparison S G Y hG hY y (form01 S G A.B i s)
      (form10 S G θ.T i s) dB dT u v)

/-- The two computations may be made in different gauges. -/
lemma comparison_across_gauges (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (i j s : S.carrier) (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom)
    (x : Fiber D Y s) (u v : S.model) :
    associatedInGauge D Y C A θ i s hi x u v =
      tauAtPoint D Y C hG hY s x (principalInGauge D C A θ j s hj u v) :=
  (comparison_in_gauge D Y hG hY C A θ i s hi x u v).trans
    (congrArg (tauAtPoint D Y C hG hY s x)
      (principal_overlap D hG C A θ i j s hi hj u v))

lemma associated_overlap (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (i j s : S.carrier) (hi : s ∈ (C i).dom) (hj : s ∈ (C j).dom)
    (x : Fiber D Y s) (u v : S.model) :
    associatedInGauge D Y C A θ i s hi x u v =
      associatedInGauge D Y C A θ j s hj x u v :=
  (comparison_across_gauges D Y hG hY C A θ i j s hi hj x u v).trans
    (comparison_in_gauge D Y hG hY C A θ j s hj x u v).symm

lemma associated_descent (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (s : S.carrier) (x : Fiber D Y s) (u v : S.model) :
    ∃! z : VerticalAt D Y s x, ∀ i (hi : s ∈ (C i).dom),
      associatedInGauge D Y C A θ i s hi x u v = z := by
  refine ⟨associatedInGauge D Y C A θ s s (C s).mem x u v, ?_, ?_⟩
  · intro i hi
    exact associated_overlap D Y hG hY C A θ i s s hi (C s).mem x u v
  · intro z hz
    exact (hz s (C s).mem).symm

/-- The unique vertical-valued form represented everywhere by the
local pseudo-curvature of the induced operator. -/
def associatedPseudoCurvature (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (s : S.carrier) (x : Fiber D Y s) (u v : S.model) : VerticalAt D Y s x :=
  Classical.choose (associated_descent D Y hG hY C A θ s x u v).exists

lemma associated_representative (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C)
    (i s : S.carrier) (hi : s ∈ (C i).dom) (x : Fiber D Y s) (u v : S.model) :
    associatedInGauge D Y C A θ i s hi x u v =
      associatedPseudoCurvature D Y hG hY C A θ s x u v :=
  (Classical.choose_spec (associated_descent D Y hG hY C A θ s x u v).exists) i hi

/-- Lemma 5.4. For every almost Higgs pair the complete
pseudo-curvature of the induced operator equals the infinitesimal
associated image of the principal pseudo-curvature. -/
theorem pseudoCurvatureCorrespondence (hG : HolomorphicProduct G)
    (hY : HolomorphicActionOps G Y) (C : PrincipalCover D)
    (A : PrincipalDolbeault D C) (θ : AdjointHiggsField D C) :
    associatedPseudoCurvature D Y hG hY C A θ =
      tauTwoForm D Y C hG hY (principalPseudoCurvature D hG C A θ) := by
  funext s x u v
  have hp := principal_representative D hG C A θ s s (C s).mem u v
  have ha := associated_representative D Y hG hY C A θ s s (C s).mem x u v
  exact ha.symm.trans
    ((comparison_in_gauge D Y hG hY C A θ s s (C s).mem x u v).trans
      (congrArg (tauAtPoint D Y C hG hY s x) hp))

end Bundle

end NzLean.NonlinearHarmonicMetrics.Lemma54

end
