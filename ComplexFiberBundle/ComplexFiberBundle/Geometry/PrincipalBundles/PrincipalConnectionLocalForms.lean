import ComplexFiberBundle.Geometry.PrincipalBundles.PrincipalFrameDifferentials

noncomputable section
open Filter
open scoped Manifold Topology
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.HolomorphicConnections
universe u w
variable {X B G : ComplexManifold.{u}} [Group G.carrier]
namespace PrincipalAtlas
variable {ι : Type w} {P : PrincipalGeometry X B G} (F : PrincipalAtlas P ι)

def GaugeLaw (a : F.Family) : Prop :=
  ∀ (i j : ι) (s : B.carrier) (hi : s ∈ F.U i) (hj : s ∈ F.U j) (v : B.model),
    a j ⟨s, hj⟩ v = adInv G (F.transition i j s) (a i ⟨s, hi⟩ v) +
      leftLog B G (F.transition i j) s v

def AdjointLaw (a : F.Family) : Prop :=
  ∀ (i j : ι) (s : B.carrier) (hi : s ∈ F.U i) (hj : s ∈ F.U j) (v : B.model),
    a j ⟨s, hj⟩ v = adInv G (F.transition i j s) (a i ⟨s, hi⟩ v)

def Represents (H : X.carrier → TLin B X) (a : F.Family) : Prop :=
  ∀ (i : ι) (x : X.carrier) (hx : P.projection.toFun x ∈ F.U i),
    F.Graph i x (a i ⟨P.projection.toFun x, hx⟩) (H x)

theorem atBase {H : X.carrier → TLin B X} {a : F.Family} (r : F.Represents H a)
    (i : ι) (x : X.carrier) (s : F.U i) (e : P.projection.toFun x = s.val) :
    F.Graph i x (a i s) (H x) := by
  have hx : P.projection.toFun x ∈ F.U i := by
    rw [e]
    exact s.property
  have h := r i x hx
  have q : (⟨P.projection.toFun x, hx⟩ : F.U i) = s := Subtype.ext e
  rw [q] at h
  exact h

theorem law_of_rep {H : X.carrier → TLin B X} {a : F.Family}
    (r : F.Represents H a) : F.GaugeLaw a := by
  intro i j s hi hj
  have e := F.overSigma j s hj
  have gi := F.atBase r i (F.sigma j s) ⟨s, hi⟩ e
  have gj := F.atBase r j (F.sigma j s) ⟨s, hj⟩ e
  exact (F.graph_law i j s hi hj (a i ⟨s, hi⟩) (a j ⟨s, hj⟩) (H (F.sigma j s)) gj).mp gi

/-- Glue tangent maps by choosing a frame at each point, constructing the
    lift at its section and transporting by the right action. The calculation
    at the identity proves the equations in every overlapping frame. -/
theorem glue (a : F.Family) (ha : F.GaugeLaw a) :
    ∃ H : X.carrier → TLin B X, F.Represents H a := by
  classical
  have localChoice (x : X.carrier) :
      ∃ L : TLin B X, ∀ (i : ι) (hi : P.projection.toFun x ∈ F.U i),
        F.Graph i x (a i ⟨P.projection.toFun x, hi⟩) L := by
    let s := P.projection.toFun x
    obtain ⟨j, hj⟩ := F.cover s
    let y := F.sigma j s
    let g := F.fiber j x
    let L := F.seed j y (a j ⟨s, hj⟩)
    have ey : P.projection.toFun y = s := F.overSigma j s hj
    have hyj : P.projection.toFun y ∈ F.U j := by
      rw [ey]
      exact hj
    have gj : F.Graph j y (a j ⟨s, hj⟩) L := F.seed_graph j y hyj _
    refine ⟨pushLift P g y L, ?_⟩
    intro i hi
    have hyi : P.projection.toFun y ∈ F.U i := by
      rw [ey]
      exact hi
    have gi : F.Graph i y (a i ⟨s, hi⟩) L :=
      (F.graph_law i j s hi hj (a i ⟨s, hi⟩) (a j ⟨s, hj⟩) L gj).mpr (ha i j s hi hj)
    have h := F.push_graph i y hyi g gi
    have ex : (P.right g).toFun y = x := F.recover j x hj
    rw [ex] at h
    exact h
  exact ⟨fun x => (localChoice x).choose, fun i x hx => (localChoice x).choose_spec i hx⟩

theorem splits_of_rep {H : X.carrier → TLin B X} {a : F.Family}
    (r : F.Represents H a) : SplitsProjection P H := by
  intro x v
  obtain ⟨i, hx⟩ := F.cover (P.projection.toFun x)
  exact (F.dchart_fst i x hx (H x v)).symm.trans (congrArg Prod.fst (r i x hx v))

theorem invariant_of_rep {H : X.carrier → TLin B X} {a : F.Family}
    (r : F.Represents H a) : InvariantLift P H := by
  intro g x
  obtain ⟨i, hx⟩ := F.cover (P.projection.toFun x)
  have hy : P.projection.toFun ((P.right g).toFun x) ∈ F.U i := by
    rw [P.right_over g x]
    exact hx
  exact F.graph_unique i ((P.right g).toFun x) hy (F.push_graph i x hx g (r i x hx))
    (F.atBase r i ((P.right g).toFun x) ⟨P.projection.toFun x, hx⟩ (P.right_over g x))

theorem unique_rep {H K : X.carrier → TLin B X} {a : F.Family}
    (h : F.Represents H a) (k : F.Represents K a) : H = K := by
  funext x
  obtain ⟨i, hx⟩ := F.cover (P.projection.toFun x)
  exact F.graph_unique i x hx (h i x hx) (k i x hx)

/-- The negative vertical coefficient in the right-invariant frame of TG,
    evaluated at an arbitrary fiber coordinate. -/
def normalized (H : X.carrier → TLin B X) (g : G.carrier) : F.Family := by
  intro i s
  let x := F.point i (s.val, g)
  let C : TLin B G := (ContinuousLinearMap.snd ℂ B.model G.model).comp
    ((F.dchart i x).comp (H x))
  let R : TLin G G := modelD G G (fun z : G.carrier => z * g⁻¹) g
  exact -(R.comp C)

theorem normalized_one (H : X.carrier → TLin B X) (i : ι) (s : F.U i) (v : B.model) :
    F.normalized H 1 i s v = -(F.dchart i (F.sigma i s.val) (H (F.sigma i s.val) v)).2 := by
  let x := F.sigma i s.val
  change -(modelD G G (fun z : G.carrier => z * (1 : G.carrier)⁻¹) 1
    (F.dchart i x (H x v)).2) = _
  rw [inv_one]
  exact congrArg (fun z : G.model => -z) (rightAtOne G (F.dchart i x (H x v)).2)

theorem normalized_eq {H : X.carrier → TLin B X} {a : F.Family}
    (r : F.Represents H a) (g : G.carrier) : F.normalized H g = a := by
  funext i s
  apply ContinuousLinearMap.ext
  intro v
  let x := F.point i (s.val, g)
  have e : P.projection.toFun x = s.val := F.over i (s.val, g) s.property
  have c : F.fiber i x = g := F.fiberPoint i (s.val, g) s.property
  have h := F.atBase r i x s e v
  rw [c] at h
  change -(modelD G G (fun z : G.carrier => z * g⁻¹) g
    (F.dchart i x (H x v)).2) = a i s v
  rw [h]
  change -(modelD G G (fun z : G.carrier => z * g⁻¹) g
    (-(rightTangent G g (a i s v)))) = _
  rw [map_neg, neg_neg]
  have k : modelD G G (fun z : G.carrier => z * g⁻¹) g
      (rightTangent G g (a i s v)) = rightTangent G (g * g⁻¹) (a i s v) :=
    P.rightTangent_right g g⁻¹ (a i s v)
  rw [k, mul_inv_cancel, rightAtOne G]

/-- Recover the graphs of an equivariant splitting from its restriction
    to the identity sections. -/
theorem recover_graphs (H : X.carrier → TLin B X) (hs : SplitsProjection P H)
    (he : InvariantLift P H) : F.Represents H (F.normalized H 1) := by
  intro i x hx
  let s : F.U i := ⟨P.projection.toFun x, hx⟩
  let y := F.sigma i s.val
  have ey : P.projection.toFun y = s.val := F.overSigma i s.val s.property
  have hy : P.projection.toFun y ∈ F.U i := by
    rw [ey]
    exact s.property
  have cy : F.fiber i y = 1 := F.fiberSigma i s.val s.property
  have base : F.Graph i y (F.normalized H 1 i s) (H y) := by
    intro v
    apply Prod.ext
    · exact (F.dchart_fst i y hy (H y v)).trans (hs y v)
    · change (F.dchart i y (H y v)).2 =
        -(rightTangent G (F.fiber i y) (F.normalized H 1 i s v))
      rw [cy, rightAtOne G, F.normalized_one H i s v, neg_neg]
  have h := F.push_graph i y hy (F.fiber i x) base
  have back : (P.right (F.fiber i x)).toFun y = x := F.recover i x hx
  rw [he (F.fiber i x) y, back] at h
  exact h

/-- Pull a covector back by the inverse base chart. The zero extension
    has no effect on differentiability inside the open domain. -/
def baseExpr (i : ι) (s : B.carrier) (a : (F.U i) → TLin B G)
    (z : B.model) : TLin B G := by
  classical
  exact if h : (chartAt B.model s).symm z ∈ F.U i then
    (a ⟨(chartAt B.model s).symm z, h⟩).comp
      (mfderiv (MI B) (MI B) (chartAt B.model s).symm z)
    else 0

/-- Holomorphic Lie-algebra-valued one-forms in base coordinates. -/
def Holomorphic (a : F.Family) : Prop :=
  ∀ (i : ι) (s : B.carrier), s ∈ F.U i →
    DifferentiableAt ℂ (F.baseExpr i s (a i)) ((chartAt B.model s) s)

/-- Holomorphicity of a splitting in product charts. Its base block is
    the identity. Its vertical block is expressed in the right-invariant
    holomorphic frame of the group, with both coordinates varying. -/
def HolomorphicLift (H : X.carrier → TLin B X) : Prop :=
  ∀ (i : ι) (s : B.carrier), s ∈ F.U i → ∀ g : G.carrier,
    DifferentiableAt ℂ (fun z : B.model × G.model =>
      F.baseExpr i s (F.normalized H ((chartAt G.model g).symm z.2) i) z.1)
      ((chartAt B.model s) s, (chartAt G.model g) g)

theorem hol_iff {H : X.carrier → TLin B X} {a : F.Family}
    (r : F.Represents H a) : F.HolomorphicLift H ↔ F.Holomorphic a := by
  have e : F.normalized H = fun _ : G.carrier => a := funext (F.normalized_eq r)
  unfold HolomorphicLift
  rw [e]
  constructor
  · intro h i s hs
    let z := (chartAt B.model s) s
    let w := (chartAt G.model (1 : G.carrier)) (1 : G.carrier)
    have hid : DifferentiableAt ℂ (id : B.model → B.model) z := differentiableAt_id
    have hc : DifferentiableAt ℂ (fun _ : B.model => w) z := by
      apply differentiableAt_const
    exact (h i s hs 1).comp z (hid.prodMk hc)
  · intro h i s hs g
    let p : B.model × G.model := ((chartAt B.model s) s, (chartAt G.model g) g)
    have hp : DifferentiableAt ℂ (Prod.fst : B.model × G.model → B.model) p :=
      differentiableAt_fst
    have ha : DifferentiableAt ℂ (F.baseExpr i s (a i)) (Prod.fst p) := h i s hs
    exact ha.comp p hp

def Compatible (a : F.Family) : Prop := F.Holomorphic a ∧ F.GaugeLaw a

abbrev CompatibleForms := {a : F.Family // F.Compatible a}

abbrev Connection :=
  {H : X.carrier → TLin B X //
    SplitsProjection P H ∧ InvariantLift P H ∧ F.HolomorphicLift H}

/-- Restriction of the negative vertical component to the chosen sections. -/
def toForms (C : F.Connection) : F.CompatibleForms := by
  have r := F.recover_graphs C.val C.property.1 C.property.2.1
  exact ⟨F.normalized C.val 1, (F.hol_iff r).mp C.property.2.2, F.law_of_rep r⟩

theorem graphs_toForms (C : F.Connection) : F.Represents C.val (F.toForms C).val :=
  F.recover_graphs C.val C.property.1 C.property.2.1

theorem bijective_toForms : Function.Bijective F.toForms := by
  constructor
  · intro C D e
    apply Subtype.ext
    have h := F.graphs_toForms C
    rw [e] at h
    exact F.unique_rep h (F.graphs_toForms D)
  · intro a
    obtain ⟨H, r⟩ := F.glue a.val a.property.2
    let C : F.Connection := ⟨H, F.splits_of_rep r, F.invariant_of_rep r,
      (F.hol_iff r).mpr a.property.1⟩
    refine ⟨C, ?_⟩
    apply Subtype.ext
    exact F.normalized_eq r 1

theorem baseExpr_add (i : ι) (s : B.carrier) (a b : (F.U i) → TLin B G) :
    F.baseExpr i s (a + b) = F.baseExpr i s a + F.baseExpr i s b := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  by_cases h : (chartAt B.model s).symm z ∈ F.U i
  · simp only [baseExpr, dite_eq_left h, Pi.add_apply]
    rfl
  · simp only [baseExpr, dite_eq_right h, Pi.add_apply, add_zero]

theorem hol_add_iff (a d : F.Family) (ha : F.Holomorphic a) :
    F.Holomorphic (a + d) ↔ F.Holomorphic d := by
  constructor
  · intro h i s hs
    have q : DifferentiableAt ℂ (F.baseExpr i s (a i + d i)) ((chartAt B.model s) s) :=
      h i s hs
    rw [F.baseExpr_add] at q
    have k : DifferentiableAt ℂ
        ((F.baseExpr i s (a i) + F.baseExpr i s (d i)) - F.baseExpr i s (a i))
        ((chartAt B.model s) s) := q.sub (ha i s hs)
    rw [add_sub_cancel_left] at k
    exact k
  · intro h i s hs
    change DifferentiableAt ℂ (F.baseExpr i s (a i + d i)) ((chartAt B.model s) s)
    rw [F.baseExpr_add]
    exact (ha i s hs).add (h i s hs)

/-- Subtraction cancels the inhomogeneous logarithmic derivative. -/
theorem law_add_iff (a d : F.Family) (ha : F.GaugeLaw a) :
    F.GaugeLaw (a + d) ↔ F.AdjointLaw d := by
  unfold GaugeLaw AdjointLaw
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun s =>
    forall_congr' fun hi => forall_congr' fun hj => forall_congr' fun v => ?_
  change a j ⟨s, hj⟩ v + d j ⟨s, hj⟩ v =
    adInv G (F.transition i j s) (a i ⟨s, hi⟩ v + d i ⟨s, hi⟩ v) +
      leftLog B G (F.transition i j) s v ↔ _
  rw [ha i j s hi hj v, map_add,
    add_right_comm (adInv G (F.transition i j s) (a i ⟨s, hi⟩ v))
      (adInv G (F.transition i j s) (d i ⟨s, hi⟩ v)) (leftLog B G (F.transition i j) s v)]
  constructor
  · intro h
    exact add_left_cancel h
  · intro h
    rw [h]

def framePoint (i : ι) (s : B.carrier) (hi : s ∈ F.U i) : FiberOver P s :=
  ⟨F.sigma i s, F.overSigma i s hi⟩

def representatives (T : AdjointField P) : F.Family :=
  fun i s => (T s.val).val (F.framePoint i s.val s.property)

/-- Global holomorphic sections of Ω ⊗ ad P. Their values are covectors
    on each torsor, and holomorphicity is checked in the chosen frames. -/
abbrev AdjointH0 := {T : AdjointField P // F.Holomorphic (F.representatives T)}

theorem representatives_law (T : AdjointField P) : F.AdjointLaw (F.representatives T) := by
  intro i j s hi hj v
  have e : F.framePoint j s hj =
      moveInFiber P (F.framePoint i s hi) (F.transition i j s) :=
    Subtype.ext (F.section_change i j s hi hj)
  change (T s).val (F.framePoint j s hj) v =
    adInv G (F.transition i j s) ((T s).val (F.framePoint i s hi) v)
  rw [e]
  exact (T s).property (F.framePoint i s hi) (F.transition i j s) v

theorem representatives_injective : Function.Injective F.representatives := by
  intro T R h
  funext s
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := F.cover s
  let y := F.framePoint i s hi
  let g := F.fiber i x.val
  have hx : P.projection.toFun x.val ∈ F.U i := by
    rw [x.property]
    exact hi
  have ex : moveInFiber P y g = x := by
    apply Subtype.ext
    have k := F.recover i x.val hx
    rw [x.property] at k
    exact k
  have e : (T s).val y = (R s).val y :=
    congrArg (fun a : F.Family => a i ⟨s, hi⟩) h
  apply ContinuousLinearMap.ext
  intro v
  have ht := (T s).property y g v
  have hr := (R s).property y g v
  rw [ex, e] at ht
  rw [ex] at hr
  exact ht.trans hr.symm

/-- Descend a homogeneous family by constructing a covector on every
    principal torsor. Equivariance follows from differentiating conjugation. -/
theorem representatives_exist (d : F.Family) (hd : F.AdjointLaw d) :
    ∃ T : AdjointField P, F.representatives T = d := by
  classical
  have ex (s : B.carrier) : ∃ A : AdjointCotangent P s,
      ∀ (j : ι) (hj : s ∈ F.U j), A.val (F.framePoint j s hj) = d j ⟨s, hj⟩ := by
    obtain ⟨i, hi⟩ := F.cover s
    let L : FiberOver P s → TLin B G :=
      fun x => (adInv G (F.fiber i x.val)).comp (d i ⟨s, hi⟩)
    have equiv : ∀ (x : FiberOver P s) (g : G.carrier) (v : B.model),
        L (moveInFiber P x g) v = adInv G g (L x v) := by
      intro x g v
      have hx : P.projection.toFun x.val ∈ F.U i := by
        rw [x.property]
        exact hi
      change adInv G (F.fiber i ((P.right g).toFun x.val)) (d i ⟨s, hi⟩ v) =
        adInv G g (adInv G (F.fiber i x.val) (d i ⟨s, hi⟩ v))
      rw [F.act i x.val hx g, adInv_mul P]
    refine ⟨⟨L, equiv⟩, ?_⟩
    intro j hj
    apply ContinuousLinearMap.ext
    intro v
    exact (hd i j s hi hj v).symm
  refine ⟨fun s => (ex s).choose, ?_⟩
  funext j s
  exact (ex s.val).choose_spec j s.property

theorem increments (a : F.CompatibleForms) (d : F.Family) :
    F.Compatible (a.val + d) ↔ ∃! T : F.AdjointH0, F.representatives T.val = d := by
  unfold Compatible
  rw [F.hol_add_iff a.val d a.property.1, F.law_add_iff a.val d a.property.2]
  constructor
  · rintro ⟨hhol, hlaw⟩
    obtain ⟨T, ht⟩ := F.representatives_exist d hlaw
    have h : F.Holomorphic (F.representatives T) := by
      rw [ht]
      exact hhol
    refine ⟨⟨T, h⟩, ht, ?_⟩
    intro R hr
    apply Subtype.ext
    exact F.representatives_injective (hr.trans ht.symm)
  · rintro ⟨T, ht, _⟩
    rw [← ht]
    exact ⟨T.property, F.representatives_law T.val⟩

/-- Local forms and descent of holomorphic principal connections.
    The bijection includes the empty case. The last assertion identifies
    every compatible increment with a unique global adjoint-valued one-form. -/
theorem localFormsAndDescent :
    (∀ (i : ι) (s : B.carrier), s ∈ F.U i →
      P.projection.toFun (F.sigma i s) = s ∧
      MDifferentiableAt (MI B) (MI X) (F.sigma i) s ∧
      ∀ h : G.carrier, F.point i (s, h) = (P.right h).toFun (F.sigma i s)) ∧
    (∀ (i j : ι) (s : B.carrier), s ∈ F.U i → s ∈ F.U j →
      F.sigma j s = (P.right (F.transition i j s)).toFun (F.sigma i s) ∧
      MDifferentiableAt (MI B) (MI G) (F.transition i j) s) ∧
    Function.Bijective F.toForms ∧
    (∀ (C : F.Connection) (i : ι) (s : F.U i) (h : G.carrier) (v : B.model),
      F.dchart i (F.point i (s.val, h)) (C.val (F.point i (s.val, h)) v) =
        (v, -(rightTangent G h ((F.toForms C).val i s v)))) ∧
    (∀ (a : F.CompatibleForms) (d : F.Family),
      F.Compatible (a.val + d) ↔ ∃! T : F.AdjointH0, F.representatives T.val = d) := by
  refine ⟨?_, ?_, F.bijective_toForms, ?_, F.increments⟩
  · intro i s hs
    exact ⟨F.overSigma i s hs, F.holSigma i s hs, F.point_eq i s hs⟩
  · intro i j s hi hj
    exact ⟨F.section_change i j s hi hj, F.holTransition i j s hi hj⟩
  · intro C i s h v
    have k := F.atBase (F.graphs_toForms C) i (F.point i (s.val, h)) s
      (F.over i (s.val, h) s.property) v
    rw [F.fiberPoint i (s.val, h) s.property] at k
    exact k

end PrincipalAtlas
end NzLean.HolomorphicConnections

end
