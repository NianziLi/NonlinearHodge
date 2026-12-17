import ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveQuotientDifferential

noncomputable section
open Filter NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections (Conj toConj)
open NzLean.ComplexGeometry
open NzLean.ComplexGeometry.C219 (unbarVector)
open NzLean.Arithmetic.AssociatedTau
open NzLean.DifferentialGeometry.AssociatedActionOnOneForms
open NzLean.DifferentialGeometry.LiftEffectivePrincipalConnections (atlasOf EffectiveQuotient)
open scoped Manifold ContDiff Topology Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.DifferentialGeometry.AssociatedCharts231
universe u v w
attribute [local instance] realModel
attribute [local instance] modelTower
attribute [local instance] Submersion.underlyingRealManifold
variable {S G : ComplexManifold.{u}} [Group G.carrier]
  {E P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] (D : SmoothPrincipal S G E P)

def active (i s : S.carrier) : Prop := s ∈ (atlasOf D).dom i

theorem covered (s : S.carrier) : active D s s := (atlasOf D).center s

/-- With σ_j = σ_i g_{ij}, the frame change from i to j is g_{ji}. -/
def frameChange (i j s : S.carrier) : G.carrier := (atlasOf D).g j i s

def logChart (i j s : S.carrier) (z : S.model) : G.model :=
  unitChart G (frameChange D i j ((chartAt S.model s).symm z) * (frameChange D i j s)⁻¹)

def rightLog (i j s : S.carrier) (b : S.model) : G.model :=
  fderiv ℝ (logChart D i j s) (chartAt S.model s s) b

theorem logSmooth (i j s : S.carrier) (hi : active D i s) (hj : active D j s) :
    ContDiffAt ℝ ∞ (logChart D i j s) (chartAt S.model s s) ∧
    ContinuousAt (fun t => frameChange D i j t * (frameChange D i j s)⁻¹) s := by
  let g := frameChange D i j
  have ht : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞
      (fun _ : S.carrier => (g s)⁻¹) s := contMDiffAt_const
  have hm : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞
      (fun t => g t * (g s)⁻¹) s :=
    ((atlasOf D).mulSmooth s (g s,(g s)⁻¹)).comp s
      (((atlasOf D).smooth j i s hj hi).prodMk ht)
  refine ⟨?_,hm.continuousAt⟩
  have hd := (contMDiffAt_iff.mp hm).2
  change ContDiffWithinAt ℝ ∞
    (fun z : S.model => chartAt G.model (g s * (g s)⁻¹)
      (g ((chartAt S.model s).symm z) * (g s)⁻¹))
    (Set.range (@id S.model)) (chartAt S.model s s) at hd
  rw [mul_inv_cancel,Set.range_id,contDiffWithinAt_univ] at hd
  exact hd

section AssociatedFibers

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

def effTransition (i j s : S.carrier) : (representation G Y).range :=
  effectiveGroupMap G Y (frameChange D i j s)

theorem effectiveAtlas :
    (∀ i s,active D i s → effTransition D Y i i s = 1) ∧
    ∀ i j k s,active D i s → active D j s → active D k s →
      effTransition D Y i k s = effTransition D Y j k s * effTransition D Y i j s := by
  constructor
  · intro i s hi
    unfold effTransition frameChange
    rw [(atlasOf D).diagonal i s hi,map_one]
  · intro i j k s hi hj hk
    unfold effTransition frameChange
    rw [(atlasOf D).cocycle k j i s hk hj hi,map_mul]

theorem effectiveTransitionSmooth (i j s : S.carrier)
    (hi : active D i s) (hj : active D j s) :
    ImageSmooth G Y S (effTransition D Y i j) s := by
  refine ⟨frameChange D i j,(atlasOf D).smooth j i s hj hi,?_⟩
  exact Filter.Eventually.of_forall fun _ => rfl

def gamma (i j s : S.carrier) : Equiv.Perm Y.carrier := (effTransition D Y i j s).val

theorem gamma_apply (i j s : S.carrier) (y : Y.carrier) :
    gamma D Y i j s y = frameChange D i j s • y := rfl

/-- An associated fiber element is specified by its compatible coordinates
in all principal frames containing the base point. -/
abbrev Fiber (s : S.carrier) :=
  {x : ∀ i,active D i s → Y.carrier //
    ∀ i j (hi : active D i s) (hj : active D j s),x j hj = gamma D Y i j s (x i hi)}

abbrev Total := Σ s : S.carrier,Fiber D Y s

def inFrame (i s : S.carrier) (hi : active D i s) : Fiber D Y s ≃ Y.carrier where
  toFun x := x.val i hi
  invFun y := ⟨fun j _ => gamma D Y i j s y,by
    intro j k hj hk
    change frameChange D i k s • y = frameChange D j k s • (frameChange D i j s • y)
    unfold frameChange
    rw [(atlasOf D).cocycle k j i s hk hj hi,mul_smul]⟩
  left_inv x := by
    apply Subtype.ext
    funext j hj
    exact (x.property i j hi hj).symm
  right_inv y := by
    change (atlasOf D).g i i s • y = y
    rw [(atlasOf D).diagonal i s hi,one_smul]

theorem inFrame_change (i j s : S.carrier) (hi : active D i s) (hj : active D j s)
    (x : Fiber D Y s) :
    inFrame D Y j s hj x = gamma D Y i j s (inFrame D Y i s hi x) :=
  x.property i j hi hj

/-- Fiber and base blocks of the derivative of the product coordinate change
(s,y) ↦ (s,g_{ji}(s)·y). -/
def fiberD (i j s : S.carrier) (y : Y.carrier) : Y.model →L[ℂ] Y.model :=
  fderiv ℂ (fun z : Y.model => chartAt Y.model (gamma D Y i j s y)
    (gamma D Y i j s ((chartAt Y.model y).symm z))) (chartAt Y.model y y)

theorem fiberD_eq (i j s : S.carrier) (y : Y.carrier) :
    fiberD D Y i j s y = leftDerivative G Y (frameChange D i j s) y := rfl

def baseVariation (i j s : S.carrier) (b : S.model) (y : Y.carrier) : Y.model :=
  fderiv ℝ (fun z : S.model => chartAt Y.model (gamma D Y i j s y)
    (gamma D Y i j ((chartAt S.model s).symm z) y)) (chartAt S.model s s) b

end AssociatedFibers

section PrincipalCoordinates

theorem inPrincipalChart (i : S.carrier) (p : P)
    (hi : active D i (D.projection p)) : p ∈ (D.triv i).source := by
  rw [(D.triv i).source_eq]
  exact hi

theorem firstCoordinate (i : S.carrier) (p : P) (hp : p ∈ (D.triv i).source) :
    ((D.triv i) p).1 = D.projection p := by
  exact (D.triv i).proj_toFun p hp

def unitSection (i s : S.carrier) : P :=
  (D.triv i).toOpenPartialHomeomorph.symm (s,1)

theorem unitSection_spec (i s : S.carrier) (hi : active D i s) :
    (D.triv i) (unitSection D i s) = (s,1) ∧
    D.projection (unitSection D i s) = s ∧ unitSection D i s ∈ (D.triv i).source := by
  have ht : (s,(1 : G.carrier)) ∈ (D.triv i).target := by
    rw [(D.triv i).target_eq]
    exact ⟨hi,Set.mem_univ _⟩
  have hs : unitSection D i s ∈ (D.triv i).source :=
    (D.triv i).toOpenPartialHomeomorph.map_target ht
  have he : (D.triv i) (unitSection D i s) = (s,1) :=
    (D.triv i).toOpenPartialHomeomorph.right_inv ht
  refine ⟨he,?_,hs⟩
  rw [← firstCoordinate D i _ hs,he]

theorem labelChange (i j : S.carrier) (p : P)
    (hi : active D i (D.projection p)) (hj : active D j (D.projection p)) :
    ((D.triv j) p).2 = frameChange D i j (D.projection p) * ((D.triv i) p).2 := by
  let s := D.projection p
  let a := unitSection D i s
  let g := ((D.triv i) p).2
  obtain ⟨ea,pa,ha⟩ := unitSection_spec D i s hi
  have hp := inPrincipalChart D i p hi
  have hr : D.right a g ∈ (D.triv i).source := by
    apply inPrincipalChart D
    rw [D.over]
    change active D i (D.projection (unitSection D i s))
    rw [pa]
    exact hi
  have hja : a ∈ (D.triv j).source := by
    apply inPrincipalChart D
    change active D j (D.projection (unitSection D i s))
    rw [pa]
    exact hj
  have hb : D.right a g = p := by
    apply (D.triv i).toOpenPartialHomeomorph.injOn hr hp
    change (D.triv i) (D.right a g) = (D.triv i) p
    apply Prod.ext
    · rw [firstCoordinate D i _ hr,firstCoordinate D i _ hp,D.over]
      exact pa
    · change ((D.triv i) (D.right (unitSection D i s) g)).2 = g
      rw [D.label i _ ha,ea]
      exact one_mul _
  have ht := congrArg (fun r => ((D.triv j) r).2) hb
  change ((D.triv j) (D.right a g)).2 = ((D.triv j) p).2 at ht
  rw [D.label j _ hja] at ht
  exact ht.symm

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

def associatedPoint (s : S.carrier) (p : P) (hp : D.projection p = s)
    (y : Y.carrier) : Fiber D Y s :=
  ⟨fun i _ => ((D.triv i) p).2 • y,by
    intro i j hi hj
    subst s
    change ((D.triv j) p).2 • y = frameChange D i j (D.projection p) • (((D.triv i) p).2 • y)
    rw [labelChange D i j p hi hj,mul_smul]⟩

/-- The glued fiber is the associated quotient of P_s × Y. Both covering
by representatives and the exact orbit relation are checked. -/
theorem associatedQuotient (s : S.carrier) :
    (∀ x : Fiber D Y s,∃ p : P,∃ hp : D.projection p = s,∃ y : Y.carrier,
      associatedPoint D Y s p hp y = x) ∧
    ∀ (p r : P) (hp : D.projection p = s) (hr : D.projection r = s) (y z : Y.carrier),
      associatedPoint D Y s p hp y = associatedPoint D Y s r hr z ↔
        ∃ g : G.carrier,D.right p g = r ∧ g • z = y := by
  have hs := covered D s
  constructor
  · intro x
    obtain ⟨he,hp,_⟩ := unitSection_spec D s s hs
    refine ⟨unitSection D s s,hp,inFrame D Y s s hs x,?_⟩
    apply (inFrame D Y s s hs).injective
    change ((D.triv s) (unitSection D s s)).2 • inFrame D Y s s hs x = inFrame D Y s s hs x
    rw [he]
    exact one_smul _ _
  · intro p r hp hr y z
    have hps : p ∈ (D.triv s).source := by
      apply inPrincipalChart D
      rw [hp]
      exact hs
    have hrs : r ∈ (D.triv s).source := by
      apply inPrincipalChart D
      rw [hr]
      exact hs
    constructor
    · intro he
      let g := ((D.triv s) p).2⁻¹ * ((D.triv s) r).2
      have hg : D.right p g ∈ (D.triv s).source := by
        apply inPrincipalChart D
        rw [D.over,hp]
        exact hs
      refine ⟨g,?_,?_⟩
      · apply (D.triv s).toOpenPartialHomeomorph.injOn hg hrs
        change (D.triv s) (D.right p g) = (D.triv s) r
        apply Prod.ext
        · rw [firstCoordinate D s _ hg,firstCoordinate D s _ hrs,D.over,hp,hr]
        · rw [D.label s _ hps]
          unfold g
          rw [← mul_assoc,mul_inv_cancel,one_mul]
      · have eh : ((D.triv s) p).2 • y = ((D.triv s) r).2 • z :=
          congrArg (inFrame D Y s s hs) he
        unfold g
        rw [mul_smul,← eh,inv_smul_smul]
    · rintro ⟨g,eg,ey⟩
      apply Subtype.ext
      funext i hi
      have hpi : p ∈ (D.triv i).source := by
        apply inPrincipalChart D
        rw [hp]
        exact hi
      change ((D.triv i) p).2 • y = ((D.triv i) r).2 • z
      rw [← eg,D.label i _ hpi,mul_smul,ey]

end PrincipalCoordinates

variable {Y : ComplexManifold.{u}} [MulAction G.carrier Y.carrier]

/-- Differentiate g(t)y = (g(t)g(s)⁻¹)(g(s)y). -/
theorem variation_eq (h : HolAction G Y) (i j s : S.carrier)
    (hi : active D i s) (hj : active D j s) (b : S.model) (y : Y.carrier) :
    baseVariation D Y i j s b y =
      -((tau0 h (rightLog D i j s b)).val (gamma D Y i j s y)) := by
  let g := frameChange D i j
  let c := chartAt S.model s
  let a := unitChart G
  let p := g s • y
  let L := logChart D i j s
  let X := actionAtOne G Y p
  let V : S.model → Y.model := fun z => chartAt Y.model p (g (c.symm z) • y)
  have hs : s ∈ c.source := mem_chart_source _ _
  have h0 : L (c s) = a 1 := by
    change a (g (c.symm (c s)) * (g s)⁻¹) = a 1
    rw [c.left_inv hs,mul_inv_cancel]
  obtain ⟨hl,hc⟩ := logSmooth D i j s hi hj
  have ho : HasFDerivAt X ((fderiv ℂ X (a 1)).restrictScalars ℝ) (L (c s)) := by
    rw [h0]
    exact ((orbitSmooth h p).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hL : HasFDerivAt L (fderiv ℝ L (c s)) (c s) :=
    (hl.differentiableAt (by simp)).hasFDerivAt
  have he : V =ᶠ[𝓝 (c s)] X ∘ L := by
    have ht : ContinuousAt (fun t => g t * (g s)⁻¹) (c.symm (c s)) := by
      rw [c.left_inv hs]
      exact hc
    have hm : ContinuousAt (fun z => g (c.symm z) * (g s)⁻¹) (c s) :=
      ht.comp (c.symm.continuousAt (c.map_source hs))
    have hp : g (c.symm (c s)) * (g s)⁻¹ ∈ a.source := by
      rw [c.left_inv hs,mul_inv_cancel]
      exact mem_chart_source _ _
    have hn : ∀ᶠ z in 𝓝 (c s),g (c.symm z) * (g s)⁻¹ ∈ a.source :=
      hm.eventually (a.open_source.mem_nhds hp)
    filter_upwards [hn] with z hz
    change chartAt Y.model p (g (c.symm z) • y) =
      chartAt Y.model p (a.symm (a (g (c.symm z) * (g s)⁻¹)) • (g s • y))
    rw [a.left_inv hz,mul_smul,inv_smul_smul]
  have hd : HasFDerivAt V
      (((fderiv ℂ X (a 1)).restrictScalars ℝ).comp (fderiv ℝ L (c s))) (c s) := by
    apply (ho.comp (c s) hL).congr_of_eventuallyEq
    exact he
  change fderiv ℝ V (c s) b = -((tau0 h (rightLog D i j s b)).val p)
  rw [hd.fderiv,tau_sign,neg_neg]
  rfl

/-- Convert tangent coordinates from a fixed chart to the preferred
coordinates at the point being sampled. -/
def tangentChange (S : ComplexManifold.{u}) (c t : S.carrier) : S.model →L[ℂ] S.model :=
  fderiv ℂ (fun z : S.model => chartAt S.model t ((chartAt S.model c).symm z))
    (chartAt S.model c t)

def sample (S : ComplexManifold.{u}) {V : Type u} (a : FormTable S V)
    (i c : S.carrier) (b z : S.model) : V :=
  let t := (chartAt S.model c).symm z
  a i t (tangentChange S c t b)

variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Smooth local real one-forms, extended by zero outside their frame. -/
def localForms (reg : S.model → Submodule ℂ (S.model → V)) :
    Submodule ℂ (FormTable S V) where
  carrier := {a |
    (∀ i s,¬ active D i s → ∀ b,a i s b = 0) ∧
    (∀ i c s,active D i s → s ∈ (chartAt S.model c).source → ∀ b,
      sample S a i c b ∈ reg (chartAt S.model c s)) ∧
    (∀ i s b d,a i s (b + d) = a i s b + a i s d) ∧
    ∀ i s (r : ℝ) b,a i s ((r : ℂ) • b) = (r : ℂ) • a i s b}
  zero_mem' := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i s hs b
      rfl
    · intro i c s hi hc b
      exact (reg (chartAt S.model c s)).zero_mem
    · intro i s b d
      exact (zero_add (0 : V)).symm
    · intro i s r b
      exact (smul_zero (r : ℂ)).symm
  add_mem' := by
    rintro a t ⟨a0,asmooth,aa,ar⟩ ⟨t0,ts,ta,tr⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i s hs b
      change a i s b + t i s b = 0
      rw [a0 i s hs b,t0 i s hs b,zero_add]
    · intro i c s hi hc b
      exact (reg (chartAt S.model c s)).add_mem
        (asmooth i c s hi hc b) (ts i c s hi hc b)
    · intro i s b d
      change a i s (b + d) + t i s (b + d) =
        (a i s b + t i s b) + (a i s d + t i s d)
      rw [aa,ta,add_add_add_comm]
    · intro i s r b
      change a i s ((r : ℂ) • b) + t i s ((r : ℂ) • b) =
        (r : ℂ) • (a i s b + t i s b)
      rw [ar,tr,smul_add]
  smul_mem' := by
    rintro z a ⟨a0,asmooth,aa,ar⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i s hs b
      change z • a i s b = 0
      rw [a0 i s hs b,smul_zero]
    · intro i c s hi hc b
      exact (reg (chartAt S.model c s)).smul_mem z (asmooth i c s hi hc b)
    · intro i s b d
      change z • a i s (b + d) = z • a i s b + z • a i s d
      rw [aa,smul_add]
    · intro i s r b
      change z • a i s ((r : ℂ) • b) = (r : ℂ) • z • a i s b
      rw [ar,smul_comm z (r : ℂ)]

theorem piece_mem (reg : S.model → Submodule ℂ (S.model → V))
    (a : FormTable S V) (ha : a ∈ localForms D reg) (k : ℂ) :
    piece k a ∈ localForms D reg := by
  let t : FormTable S V := fun i s b => a i s (Complex.I • b)
  have ht : t ∈ localForms D reg := by
    obtain ⟨h0,hs,hadd,hr⟩ := ha
    refine ⟨?_,?_,?_,?_⟩
    · intro i s hi b
      exact h0 i s hi (Complex.I • b)
    · intro i c s hi hc b
      have he : sample S t i c b = sample S a i c (Complex.I • b) := by
        funext z
        let p := (chartAt S.model c).symm z
        change a i p (Complex.I • tangentChange S c p b) =
          a i p (tangentChange S c p (Complex.I • b))
        exact congrArg (a i p) (map_smul (tangentChange S c p) Complex.I b).symm
      change sample S t i c b ∈ reg (chartAt S.model c s)
      rw [he]
      exact hs i c s hi hc (Complex.I • b)
    · intro i s b d
      change a i s (Complex.I • (b + d)) =
        a i s (Complex.I • b) + a i s (Complex.I • d)
      rw [smul_add,hadd]
    · intro i s r b
      change a i s (Complex.I • ((r : ℂ) • b)) =
        (r : ℂ) • a i s (Complex.I • b)
      rw [smul_comm Complex.I (r : ℂ),hr]
  exact (localForms D reg).smul_mem ((2 : ℂ)⁻¹)
    ((localForms D reg).sub_mem ha ((localForms D reg).smul_mem k ht))

def chartSpace (reg : S.model → Submodule ℂ (S.model → V))
    (rel : G.carrier → Submodule ℂ (V × V)) (q : G.model →ₗ[ℂ] V) :
    Submodule ℂ (ℂ × FormTable S V) where
  carrier := {p | p.2 ∈ localForms D reg ∧
    ∀ i j s,active D i s → active D j s → ∀ b,
      (p.2 i s b,p.2 j s b + p.1 • q (rightLog D i j s b)) ∈ rel (frameChange D i j s)}
  zero_mem' := by
    refine ⟨(localForms D reg).zero_mem,?_⟩
    intro i j s hi hj b
    change ((0 : V),(0 : V) + (0 : ℂ) • q (rightLog D i j s b)) ∈ rel (frameChange D i j s)
    rw [zero_smul,zero_add]
    exact (rel (frameChange D i j s)).zero_mem
  add_mem' := by
    rintro p t ⟨hp,pc⟩ ⟨ht,tc⟩
    refine ⟨(localForms D reg).add_mem hp ht,?_⟩
    intro i j s hi hj b
    let v := q (rightLog D i j s b)
    change (p.2 i s b + t.2 i s b,
      (p.2 j s b + t.2 j s b) + (p.1 + t.1) • v) ∈ rel (frameChange D i j s)
    rw [add_smul,add_add_add_comm]
    exact (rel (frameChange D i j s)).add_mem (pc i j s hi hj b) (tc i j s hi hj b)
  smul_mem' := by
    rintro z p ⟨hp,pc⟩
    refine ⟨(localForms D reg).smul_mem z hp,?_⟩
    intro i j s hi hj b
    let v := q (rightLog D i j s b)
    change (z • p.2 i s b,z • p.2 j s b + (z * p.1) • v) ∈ rel (frameChange D i j s)
    rw [mul_smul,← smul_add]
    exact (rel (frameChange D i j s)).smul_mem z (pc i j s hi hj b)

theorem transportCharts
    {reg : S.model → Submodule ℂ (S.model → V)}
    {reg' : S.model → Submodule ℂ (S.model → W)}
    {rel : G.carrier → Submodule ℂ (V × V)}
    {rel' : G.carrier → Submodule ℂ (W × W)}
    {q : G.model →ₗ[ℂ] V} {q' : G.model →ₗ[ℂ] W}
    (L : V →ₗ[ℂ] W)
    (hs : ∀ (x : S.model) (a : S.model → V),a ∈ reg x → (fun z => L (a z)) ∈ reg' x)
    (ht : ∀ g x y,(x,y) ∈ rel g → (L x,L y) ∈ rel' g)
    (hq : ∀ ξ,L (q ξ) = q' ξ) :
    Carries (chartSpace D reg rel q) (chartSpace D reg' rel' q') (coeffMap L) := by
  intro z a ha
  obtain ⟨⟨a0,asmooth,aa,ar⟩,ac⟩ := ha
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i s hi b
    exact (congrArg L (a0 i s hi b)).trans (map_zero L)
  · intro i c s hi hc b
    exact hs _ (sample S a i c b) (asmooth i c s hi hc b)
  · intro i s b d
    exact (congrArg L (aa i s b d)).trans (map_add L (a i s b) (a i s d))
  · intro i s r b
    exact (congrArg L (ar i s r b)).trans (map_smul L (r : ℂ) (a i s b))
  · intro i j s hi hj b
    have e := ht (frameChange D i j s) (a i s b)
      (a j s b + z • q (rightLog D i j s b)) (ac i j s hi hj b)
    rw [map_add,map_smul,hq] at e
    exact e

abbrev principalSpace : Submodule ℂ (ℂ × FormTable S G.model) :=
  chartSpace D (smoothCoordinates G.model)
    (fun g => graphImage (LinearMap.id : G.model →ₗ[ℂ] G.model) (adjoint G g)) LinearMap.id

abbrev Principal := Points (principalSpace D)

/-- The ordinary principal connection transformation law, with the
right logarithmic derivative of the change of frame. -/
theorem principal_iff (a : FormTable S G.model) :
    ((1 : ℂ),a) ∈ principalSpace D ↔
      a ∈ localForms D (smoothCoordinates G.model) ∧
      ∀ i j s,active D i s → active D j s → ∀ b,
        a j s b + rightLog D i j s b = adjoint G (frameChange D i j s) (a i s b) := by
  constructor
  · rintro ⟨ha,hp⟩
    refine ⟨ha,?_⟩
    intro i j s hi hj b
    have e := hp i j s hi hj b
    change (a i s b,a j s b + (1 : ℂ) • rightLog D i j s b) ∈
      graphImage (LinearMap.id : G.model →ₗ[ℂ] G.model) (adjoint G (frameChange D i j s)) at e
    rw [one_smul] at e
    obtain ⟨ξ,hx,hy⟩ := (graphImage_iff (LinearMap.id : G.model →ₗ[ℂ] G.model)
      (adjoint G (frameChange D i j s)) _ _).mp e
    simp only [LinearMap.id_apply] at hx hy
    subst ξ
    exact hy.symm
  · rintro ⟨ha,hp⟩
    refine ⟨ha,?_⟩
    intro i j s hi hj b
    change (a i s b,a j s b + (1 : ℂ) • rightLog D i j s b) ∈
      graphImage (LinearMap.id : G.model →ₗ[ℂ] G.model) (adjoint G (frameChange D i j s))
    rw [one_smul,hp i j s hi hj b]
    exact (graphImage_iff _ _ _ _).mpr ⟨a i s b,rfl,rfl⟩

abbrev effectiveSpace (h : HolAction G Y) : Submodule ℂ (ℂ × FormTable S (Effective h)) :=
  chartSpace D (smoothCoordinates (Effective h))
    (fun g => graphImage (quotientMap h) (adjoint G g)) (quotientMap h)

abbrev EffectivePrincipal (h : HolAction G Y) := Points (effectiveSpace D h)

theorem projectedGraph (h : HolAction G Y) (g : G.carrier) (x y : Effective h) :
    (x,y) ∈ graphImage (quotientMap h) (adjoint G g) ↔
      ∃ ξ,quotientMap h ξ = x ∧ quotientMap h (adjoint G g ξ) = y := by
  constructor
  · intro he
    obtain ⟨ξ,hx,hy⟩ := (graphImage_iff (quotientMap h) (adjoint G g) x y).mp he
    exact ⟨ξ,hx,hy⟩
  · rintro ⟨ξ,rfl,rfl⟩
    exact (graphImage_iff (quotientMap h) (adjoint G g) _ _).mpr ⟨ξ,rfl,rfl⟩

/-- Principal transformation law modulo velocities in the group kernel.
No lifting of an entire connection is assumed. -/
theorem effectiveJetLaw (hg : ComplexGroup G) (h : HolAction G Y)
    (a : FormTable S (Effective h)) :
    ((1 : ℂ),a) ∈ effectiveSpace D h ↔
      a ∈ localForms D (smoothCoordinates (Effective h)) ∧
      ∀ i j s,active D i s → active D j s → ∀ b,
        ∃ ξ η,quotientMap h ξ = a i s b ∧ quotientMap h η = a j s b ∧
          KernelVelocity G Y (adjoint G (frameChange D i j s) ξ - (η + rightLog D i j s b)) := by
  have step (i j s : S.carrier) (b : S.model) :
      (a i s b,a j s b + (1 : ℂ) • quotientMap h (rightLog D i j s b)) ∈
        graphImage (quotientMap h) (adjoint G (frameChange D i j s)) ↔
      ∃ ξ η,quotientMap h ξ = a i s b ∧ quotientMap h η = a j s b ∧
        KernelVelocity G Y (adjoint G (frameChange D i j s) ξ - (η + rightLog D i j s b)) := by
    rw [one_smul,projectedGraph]
    constructor
    · rintro ⟨ξ,hx,hy⟩
      obtain ⟨η,he⟩ := quotientOnto h (a j s b)
      refine ⟨ξ,η,hx,he,?_⟩
      rw [← kernelVelocity_iff hg h,map_sub,map_add,sub_eq_zero,he,hy]
    · rintro ⟨ξ,η,hx,he,hy⟩
      rw [← kernelVelocity_iff hg h,map_sub,map_add,sub_eq_zero,he] at hy
      exact ⟨ξ,hx,hy⟩
  constructor
  · rintro ⟨ha,hc⟩
    exact ⟨ha,fun i j s hi hj b => (step i j s b).mp (hc i j s hi hj b)⟩
  · rintro ⟨ha,hc⟩
    exact ⟨ha,fun i j s hi hj b => (step i j s b).mpr (hc i j s hi hj b)⟩

end NzLean.DifferentialGeometry.AssociatedCharts231
end
