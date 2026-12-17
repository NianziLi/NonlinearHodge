import ComplexFiberBundle.Geometry.AssociatedBundles.MixedDolbeaultCalculus

noncomputable section
open Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.FlatCharts
open NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
open NzLean.ComplexGeometry.AssociatedBundle (HolomorphicAction coeff01)
open NzLean.HolomorphicConnections.AssociatedLiftChartChange (td td_comp td_pair)
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.Theorem237
universe u
variable {R S G Y : ComplexManifold.{u}}
variable [Group G.carrier]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {P : PrincipalGeometry R S G} {A : Coefficients G V} {B : Coefficients G W}
variable [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

/- Point-indexed covers are cofinal, by choosing an open member of a
   given cover containing each point. We allow common refinements. -/

def Same (P : PrincipalGeometry R S G) (s : S.carrier) (a b : Raw S V) : Prop :=
  ∀ k, s ∈ (baseCover P).U k → ∀ v, a k s v = b k s v

def Cycle (P : PrincipalGeometry R S G) (O : PointCover S)
    (c : S.carrier → S.carrier → Raw S V) : Prop :=
  ∀ i j l s, s ∈ O.U i → s ∈ O.U j → s ∈ O.U l →
    Same P s (c i j + c j l) (c i l)

structure Cech (P : PrincipalGeometry R S G) (A : Coefficients G V) where
  O : PointCover S
  c : S.carrier → S.carrier → Raw S V
  hol : ∀ i j s, s ∈ O.U i → s ∈ O.U j → Hol P A (c i j) s
  cycle : Cycle P O c

def CechBoundary (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (a b : Cech P A) : Prop :=
  ∃ (O : PointCover S) (t : S.carrier → Raw S V),
    (∀ i, O.U i ⊆ a.O.U i ∩ b.O.U i) ∧
    (∀ i s, s ∈ O.U i → Hol P A (t i) s) ∧
    ∀ i j s, s ∈ O.U i → s ∈ O.U j →
      Same P s (a.c i j - b.c i j) (t j - t i)

theorem cech_refl (a : Cech P A) : CechBoundary P A a a := by
  refine ⟨a.O,fun _ => 0,fun _ _ hs => ⟨hs,hs⟩,fun _ s _ => hol_zero P A s,?_⟩
  intro i j s hi hj k hk v
  change a.c i j k s v - a.c i j k s v = (0 : V) - 0
  abel

theorem cech_symm {a b : Cech P A} (h : CechBoundary P A a b) :
    CechBoundary P A b a := by
  obtain ⟨O,t,r,ht,e⟩ := h
  refine ⟨O,fun i => -t i,fun i _ hs => ⟨(r i hs).2,(r i hs).1⟩,
    fun i s hs => hol_neg (ht i s hs),?_⟩
  intro i j s hi hj k hk v
  have q := e i j s hi hj k hk v
  change a.c i j k s v - b.c i j k s v = t j k s v - t i k s v at q
  change b.c i j k s v - a.c i j k s v = -t j k s v - -t i k s v
  rw [sub_eq_iff_eq_add.mp q]
  abel

theorem cech_trans {a b c : Cech P A} (h : CechBoundary P A a b)
    (g : CechBoundary P A b c) : CechBoundary P A a c := by
  obtain ⟨O,t,r,ht,e⟩ := h
  obtain ⟨U,u,l,hu,f⟩ := g
  refine ⟨commonCover O U,fun i => t i - -u i,
    fun i _ hs => ⟨(r i hs.1).1,(l i hs.2).2⟩,
    fun i s hs => hol_sub (ht i s hs.1) (hol_neg (hu i s hs.2)),?_⟩
  intro i j s hi hj k hk v
  have q := e i j s hi.1 hj.1 k hk v
  have p := f i j s hi.2 hj.2 k hk v
  change a.c i j k s v - b.c i j k s v = t j k s v - t i k s v at q
  change b.c i j k s v - c.c i j k s v = u j k s v - u i k s v at p
  change a.c i j k s v - c.c i j k s v =
    (t j k s v - -u j k s v) - (t i k s v - -u i k s v)
  rw [sub_eq_iff_eq_add.mp q,sub_eq_iff_eq_add.mp p]
  abel

def cechRel (P : PrincipalGeometry R S G) (A : Coefficients G V) : Setoid (Cech P A) where
  r := CechBoundary P A
  iseqv := by
    constructor
    · intro a
      exact cech_refl a
    · intro a b h
      exact cech_symm h
    · intro a b c h g
      exact cech_trans h g

abbrev CechH1 (P : PrincipalGeometry R S G) (A : Coefficients G V) :=
  Quotient (cechRel P A)

def cechClass (a : Cech P A) : CechH1 P A := Quotient.mk (cechRel P A) a

theorem cechClass_congr (a b : Cech P A) (ho : a.O = b.O)
    (hc : ∀ i j, a.c i j = b.c i j) : cechClass a = cechClass b := by
  suffices e : CechBoundary P A a b from Quotient.sound e
  refine ⟨a.O,fun _ => 0,?_,fun _ s _ => hol_zero P A s,?_⟩
  · intro i s hs
    exact ⟨hs,by rw [← ho]; exact hs⟩
  · intro i j s hi hj
    rw [hc i j,sub_self,sub_zero]
    intro k hk v
    rfl

/-- The principal Atiyah extension cocycle σⱼ − σᵢ. -/
def atiyahCocycle (P : PrincipalGeometry R S G) : Cech P (adCoeff P) where
  O := baseCover P
  c i j := flatLift P j - flatLift P i
  hol := splitting_difference_hol P
  cycle := by
    intro i j l s hi hj hl k hk v
    change (flatLift P j k s v - flatLift P i k s v) +
      (flatLift P l k s v - flatLift P j k s v) = flatLift P l k s v - flatLift P i k s v
    abel

def atiyahClass (P : PrincipalGeometry R S G) : CechH1 P (adCoeff P) :=
  cechClass (atiyahCocycle P)

def sendCech (T : V →ₗ[ℂ] W) (h : Intertwines A B T) (a : Cech P A) : Cech P B where
  O := a.O
  c i j := post T (a.c i j)
  hol i j s hi hj := hol_post h (a.hol i j s hi hj)
  cycle := by
    intro i j l s hi hj hl k hk v
    change T (a.c i j k s v) + T (a.c j l k s v) = T (a.c i l k s v)
    rw [← map_add]
    exact congrArg T (a.cycle i j l s hi hj hl k hk v)

theorem sendCech_boundary (T : V →ₗ[ℂ] W) (h : Intertwines A B T)
    {a b : Cech P A} (e : CechBoundary P A a b) :
    CechBoundary P B (sendCech T h a) (sendCech T h b) := by
  obtain ⟨O,t,r,ht,hc⟩ := e
  refine ⟨O,fun i => post T (t i),r,fun i s hs => hol_post h (ht i s hs),?_⟩
  intro i j s hi hj k hk v
  change T (a.c i j k s v) - T (b.c i j k s v) = T (t j k s v) - T (t i k s v)
  rw [← map_sub,← map_sub]
  exact congrArg T (hc i j s hi hj k hk v)

def sendH1 (P : PrincipalGeometry R S G) (T : V →ₗ[ℂ] W) (h : Intertwines A B T) :
    CechH1 P A → CechH1 P B :=
  Quotient.lift (fun a : Cech P A => cechClass (sendCech T h a))
    (fun _ _ e => Quotient.sound (sendCech_boundary T h e))

/- A mixed tensor value at s is given by the first jet of a local smooth
   coefficient-valued one-form. Smoothness and closedness on global
   mixed forms are imposed separately by the alternating differential. -/

def TensorValues (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (F : MixedTable S V) : Prop :=
  ∀ s, ∃ a : Raw S V, (∀ᶠ t in 𝓝 s, Smooth P A a t) ∧ Equal11 P s (dbar a) F

def Closed11 (P : PrincipalGeometry R S G) (F : MixedTable S V) : Prop :=
  ∀ k (p : S.model → S.carrier) x, p x ∈ (baseCover P).U k → Plot S p x → ∀ v L,
    (∀ w, ContDiffAt ℝ ∞ (fun z => F k p z v w L) x) ∧
    ∀ w r, mixedDeriv (fun z => F k p z v w L) x r =
      mixedDeriv (fun z => F k p z v r L) x w

abbrev GlobalMixed (P : PrincipalGeometry R S G) (A : Coefficients G V) :=
  {F : MixedTable S V // TensorValues P A F ∧ Closed11 P F}

/-- Boundaries are derivatives of a single global smooth one-form. -/
def GlobalBoundary (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (F H : MixedTable S V) : Prop :=
  ∃ a : Raw S V, (∀ s, Smooth P A a s) ∧ ∀ s, Equal11 P s (dbar a) (F - H)

theorem global_refl (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (F : MixedTable S V) : GlobalBoundary P A F F := by
  refine ⟨0,fun s => (hol_zero P A s).1,?_⟩
  intro s
  rw [sub_self]
  exact (hol_zero P A s).2

theorem global_symm {F H : MixedTable S V} (h : GlobalBoundary P A F H) :
    GlobalBoundary P A H F := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨-a,fun s => smooth_neg (ha s),?_⟩
  intro s
  have d := equal11_trans (dbar_neg (ha s).2) (equal11_neg (e s))
  rw [neg_sub] at d
  exact d

theorem global_trans {F H K : MixedTable S V} (h : GlobalBoundary P A F H)
    (g : GlobalBoundary P A H K) : GlobalBoundary P A F K := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,f⟩ := global_symm g
  refine ⟨a - b,fun s => smooth_sub (ha s) (hb s),?_⟩
  intro s
  have d := equal11_trans (dbar_sub (ha s).2 (hb s).2) (equal11_sub (e s) (f s))
  rw [show F - H - (K - H) = F - K by abel] at d
  exact d

def mixedRel (P : PrincipalGeometry R S G) (A : Coefficients G V) :
    Setoid (GlobalMixed P A) where
  r a b := GlobalBoundary P A a.val b.val
  iseqv := by
    constructor
    · intro a
      exact global_refl P A a.val
    · intro a b h
      exact global_symm h
    · intro a b c h g
      exact global_trans h g

abbrev Dolbeault11 (P : PrincipalGeometry R S G) (A : Coefficients G V) :=
  Quotient (mixedRel P A)

def class11 (a : GlobalMixed P A) : Dolbeault11 P A := Quotient.mk (mixedRel P A) a

theorem class11_eq_iff (a b : GlobalMixed P A) :
    class11 a = class11 b ↔ GlobalBoundary P A a.val b.val :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def opposite (F : GlobalMixed P A) : GlobalMixed P A := by
  refine ⟨-F.val,?_,?_⟩
  · intro s
    obtain ⟨a,ha,e⟩ := F.property.1 s
    refine ⟨-a,?_,equal11_trans (dbar_neg ha.self_of_nhds.2) (equal11_neg e)⟩
    filter_upwards [ha] with t ht
    exact smooth_neg ht
  · intro k p x hk hp v L
    obtain ⟨hs,he⟩ := F.property.2 k p x hk hp v L
    refine ⟨fun w => (hs w).neg,?_⟩
    intro w r
    change mixedDeriv (-(fun z => F.val k p z v w L)) x r =
      mixedDeriv (-(fun z => F.val k p z v r L)) x w
    rw [mixedDeriv_neg ((hs w).differentiableAt (by simp)),
      mixedDeriv_neg ((hs r).differentiableAt (by simp)),he w r]

theorem opposite_boundary {F H : GlobalMixed P A}
    (h : GlobalBoundary P A F.val H.val) :
    GlobalBoundary P A (opposite F).val (opposite H).val := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨-a,fun s => smooth_neg (ha s),?_⟩
  intro s
  have q := equal11_trans (dbar_neg (ha s).2) (equal11_neg (e s))
  rw [show -(F.val - H.val) = -F.val - -H.val by abel] at q
  exact q

def negative11 (P : PrincipalGeometry R S G) (A : Coefficients G V) :
    Dolbeault11 P A → Dolbeault11 P A :=
  Quotient.lift (fun a : GlobalMixed P A => class11 (opposite a))
    (fun a b e => Quotient.sound (opposite_boundary (F := a) (H := b) e))

theorem negative_twice (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (z : Dolbeault11 P A) : negative11 P A (negative11 P A z) = z := by
  refine Quotient.inductionOn z ?_
  intro a
  change class11 (opposite (opposite a)) = class11 a
  apply congrArg (fun b : GlobalMixed P A => class11 b)
  apply Subtype.ext
  exact neg_neg a.val

def post11 (T : V →ₗ[ℂ] W) (F : MixedTable S V) : MixedTable S W :=
  fun k p x v w L => F k p x v w (L.comp T)

omit [IsScalarTower ℝ ℂ S.model] in
theorem dbar_post (T : V →ₗ[ℂ] W) (a : Raw S V) :
    dbar (post T a) = post11 T (dbar a) := by
  funext k p x v w L
  rfl

def sendRepresentative (T : V →ₗ[ℂ] W) (h : Intertwines A B T)
    (F : GlobalMixed P A) : GlobalMixed P B := by
  refine ⟨post11 T F.val,?_,?_⟩
  · intro s
    obtain ⟨a,ha,e⟩ := F.property.1 s
    refine ⟨post T a,?_,?_⟩
    · filter_upwards [ha] with t ht
      exact smooth_post h ht
    · intro k hk p x ex hp v w L
      exact e k hk p x ex hp v w (L.comp T)
  · intro k p x hk hp v L
    exact F.property.2 k p x hk hp v (L.comp T)

theorem sendRepresentative_boundary (T : V →ₗ[ℂ] W) (h : Intertwines A B T)
    {F H : GlobalMixed P A} (e : GlobalBoundary P A F.val H.val) :
    GlobalBoundary P B (sendRepresentative T h F).val (sendRepresentative T h H).val := by
  obtain ⟨a,ha,he⟩ := e
  refine ⟨post T a,fun s => smooth_post h (ha s),?_⟩
  intro s k hk p x ex hp v w L
  exact he s k hk p x ex hp v w (L.comp T)

def send11 (P : PrincipalGeometry R S G) (T : V →ₗ[ℂ] W) (h : Intertwines A B T) :
    Dolbeault11 P A → Dolbeault11 P B :=
  Quotient.lift (fun a : GlobalMixed P A => class11 (sendRepresentative T h a))
    (fun a b e => Quotient.sound (sendRepresentative_boundary T h (F := a) (H := b) e))

theorem send11_negative (P : PrincipalGeometry R S G) (T : V →ₗ[ℂ] W)
    (h : Intertwines A B T) (z : Dolbeault11 P A) :
    send11 P T h (negative11 P A z) = negative11 P B (send11 P T h z) := by
  refine Quotient.inductionOn z ?_
  intro a
  change class11 (sendRepresentative T h (opposite a)) =
    class11 (opposite (sendRepresentative T h a))
  apply congrArg (fun b : GlobalMixed P B => class11 b)
  apply Subtype.ext
  rfl

/- With the Čech–Dolbeault convention of the paper, a mixed form with
   local primitives bᵢ corresponds to the cocycle bᵢ − bⱼ. -/

structure Primitives (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (F : MixedTable S V) where
  O : PointCover S
  b : S.carrier → Raw S V
  regular : ∀ i s, s ∈ O.U i → Smooth P A (b i) s
  represents : ∀ i s, s ∈ O.U i → Equal11 P s (dbar (b i)) F

variable {F H : MixedTable S V}

omit [IsScalarTower ℝ ℂ S.model] in
theorem primitives_closed (u : Primitives P A F) : Closed11 P F := by
  intro k p x hk hp v L
  let i := p x
  let f := sample (u.b i) k p v L
  have h : ContDiffAt ℝ ∞ f x :=
    (u.regular i (p x) (u.O.center i)).2 k hk p x rfl hp v L
  have e (w : S.model) : (fun z => F k p z v w L) =ᶠ[𝓝 x]
      (fun z => mixedDeriv f z w) := by
    have hu : ∀ᶠ t in 𝓝 (p x), t ∈ u.O.U i := (u.O.op i).mem_nhds (u.O.center i)
    have hc : ∀ᶠ t in 𝓝 (p x), t ∈ (baseCover P).U k :=
      ((baseCover P).op k).mem_nhds hk
    filter_upwards [near_near hp,hp.self_of_nhds.continuousAt.tendsto.eventually hu,
      hp.self_of_nhds.continuousAt.tendsto.eventually hc] with z hz hzu hzk
    exact (u.represents i (p z) hzu k hzk p z rfl hz v w L).symm
  refine ⟨fun w => (mixedDeriv_smooth h w).congr_of_eventuallyEq (e w),?_⟩
  intro w r
  exact (mixedDeriv_germ (e w) r).trans
    ((mixedDeriv_comm h w r).trans (mixedDeriv_germ (e r) w).symm)

def globalOf (u : Primitives P A F) : GlobalMixed P A := by
  refine ⟨F,?_,primitives_closed u⟩
  intro s
  refine ⟨u.b s,?_,u.represents s s (u.O.center s)⟩
  filter_upwards [(u.O.op s).mem_nhds (u.O.center s)] with t ht
  exact u.regular s t ht

def primitiveCocycle (u : Primitives P A F) : Cech P A where
  O := u.O
  c i j := u.b i - u.b j
  hol i j s hi hj := by
    have a := u.regular i s hi
    have b := u.regular j s hj
    have q := equal11_trans (dbar_sub a.2 b.2)
      (equal11_sub (u.represents i s hi) (u.represents j s hj))
    rw [sub_self] at q
    exact ⟨smooth_sub a b,q⟩
  cycle := by
    intro i j l s hi hj hl k hk v
    change (u.b i k s v - u.b j k s v) + (u.b j k s v - u.b l k s v) =
      u.b i k s v - u.b l k s v
    abel

theorem exact_to_cech (u : Primitives P A F) (v : Primitives P A H)
    (e : GlobalBoundary P A F H) :
    CechBoundary P A (primitiveCocycle u) (primitiveCocycle v) := by
  obtain ⟨a,ha,he⟩ := e
  let O := commonCover u.O v.O
  have hh (i s : S.carrier) (hs : s ∈ O.U i) : Hol P A (u.b i - v.b i - a) s := by
    have du := u.regular i s hs.1
    have dv := v.regular i s hs.2
    have d := smooth_sub du dv
    have p := equal11_trans (dbar_sub du.2 dv.2)
      (equal11_sub (u.represents i s hs.1) (v.represents i s hs.2))
    have q := equal11_trans (dbar_sub d.2 (ha s).2) (equal11_sub p (he s))
    rw [sub_self] at q
    exact ⟨smooth_sub d (ha s),q⟩
  refine ⟨O,fun i => -(u.b i - v.b i - a),fun _ _ hs => hs,
    fun i s hs => hol_neg (hh i s hs),?_⟩
  intro i j s hi hj k hk w
  change (u.b i k s w - u.b j k s w) - (v.b i k s w - v.b j k s w) =
    -(u.b j k s w - v.b j k s w - a k s w) -
      -(u.b i k s w - v.b i k s w - a k s w)
  abel

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem sample_germ {a b : Raw S V} {s : S.carrier}
    (e : ∀ᶠ t in 𝓝 s, Same P t a b)
    (k : S.carrier) (hk : s ∈ (baseCover P).U k)
    (p : S.model → S.carrier) (x : S.model) (ex : p x = s) (hp : Plot S p x)
    (v : S.model) (L : V →ₗ[ℂ] ℂ) :
    sample a k p v L =ᶠ[𝓝 x] sample b k p v L := by
  have hn : ∀ᶠ t in 𝓝 (p x), Same P t a b ∧ t ∈ (baseCover P).U k := by
    rw [ex]
    exact e.and (show ∀ᶠ t in 𝓝 s, t ∈ (baseCover P).U k from
      ((baseCover P).op k).mem_nhds hk)
  filter_upwards [hp.self_of_nhds.continuousAt.tendsto.eventually hn] with z hz
  exact congrArg L (hz.1 k hz.2 (td 𝓘(ℂ,S.model) (modelI S) p z v))

theorem regular_germ {a b : Raw S V} {s : S.carrier}
    (e : ∀ᶠ t in 𝓝 s, Same P t a b) (hb : Regular P b s) : Regular P a s := by
  intro k hk p x ex hp v L
  exact (hb k hk p x ex hp v L).congr_of_eventuallyEq
    (sample_germ e k hk p x ex hp v L)

theorem smooth_germ {a b : Raw S V} {s : S.carrier}
    (e : ∀ᶠ t in 𝓝 s, Same P t a b) (hb : Smooth P A b s) :
    Smooth P A a s ∧ Equal11 P s (dbar a) (dbar b) := by
  refine ⟨⟨?_,regular_germ e hb.2⟩,?_⟩
  · intro k l hk hl v
    rw [e.self_of_nhds l hl v,e.self_of_nhds k hk v,hb.1 k l hk hl v]
  · intro k hk p x ex hp v w L
    exact mixedDeriv_germ (sample_germ e k hk p x ex hp v L) w

/-- Corrected local primitives glue to a global Dolbeault boundary. -/
theorem cech_to_exact (u : Primitives P A F) (v : Primitives P A H)
    (e : CechBoundary P A (primitiveCocycle u) (primitiveCocycle v)) :
    GlobalBoundary P A F H := by
  obtain ⟨O,t,r,ht,hc⟩ := e
  let m : S.carrier → Raw S V := fun i => u.b i - v.b i - -t i
  let a : Raw S V := fun k s => m s k s
  have loc (i s : S.carrier) (hs : s ∈ O.U i) :
      Smooth P A (m i) s ∧ Equal11 P s (dbar (m i)) (F - H) := by
    have du := u.regular i s (r i hs).1
    have dv := v.regular i s (r i hs).2
    have d := smooth_sub du dv
    have z := hol_neg (ht i s hs)
    have p := equal11_trans (dbar_sub du.2 dv.2)
      (equal11_sub (u.represents i s (r i hs).1) (v.represents i s (r i hs).2))
    have q := equal11_trans (dbar_sub d.2 z.1.2) (equal11_sub p z.2)
    rw [sub_zero] at q
    exact ⟨smooth_sub d z.1,q⟩
  have germ (s : S.carrier) : ∀ᶠ x in 𝓝 s, Same P x a (m s) := by
    filter_upwards [(O.op s).mem_nhds (O.center s)] with x hx
    intro k hk w
    have q := hc x s x (O.center x) hx k hk w
    change (u.b x k x w - u.b s k x w) - (v.b x k x w - v.b s k x w) =
      t s k x w - t x k x w at q
    change u.b x k x w - v.b x k x w - -t x k x w =
      u.b s k x w - v.b s k x w - -t s k x w
    calc
      _ = ((u.b x k x w - u.b s k x w) - (v.b x k x w - v.b s k x w)) +
          (u.b s k x w - v.b s k x w) + t x k x w := by abel
      _ = _ := by rw [q]; abel
  have h (s : S.carrier) := smooth_germ (germ s) (loc s s (O.center s)).1
  exact ⟨a,fun s => (h s).1,fun s => equal11_trans (h s).2 (loc s s (O.center s)).2⟩

/-- The graph of the degree-one Čech–Dolbeault comparison, with the
    sign determined by the total differential (δb,∂̄b). -/
def IsDolbeaultImage (P : PrincipalGeometry R S G) (A : Coefficients G V)
    (c : CechH1 P A) (z : Dolbeault11 P A) : Prop :=
  ∃ (F : MixedTable S V) (u : Primitives P A F),
    cechClass (primitiveCocycle u) = c ∧ class11 (globalOf u) = z

theorem image_unique {c : CechH1 P A} {z w : Dolbeault11 P A}
    (hz : IsDolbeaultImage P A c z) (hw : IsDolbeaultImage P A c w) : z = w := by
  obtain ⟨F,u,hu,rfl⟩ := hz
  obtain ⟨H,v,hv,rfl⟩ := hw
  have e : CechBoundary P A (primitiveCocycle u) (primitiveCocycle v) :=
    Quotient.exact (hu.trans hv.symm)
  exact (class11_eq_iff _ _).mpr (cech_to_exact u v e)

theorem image_injective {c d : CechH1 P A} {z : Dolbeault11 P A}
    (hc : IsDolbeaultImage P A c z) (hd : IsDolbeaultImage P A d z) : c = d := by
  obtain ⟨F,u,rfl,hu⟩ := hc
  obtain ⟨H,v,rfl,hv⟩ := hd
  have e : GlobalBoundary P A F H := (class11_eq_iff _ _).mp (hu.trans hv.symm)
  exact Quotient.sound (exact_to_cech u v e)

end NzLean.ComplexGeometry.Theorem237
end
