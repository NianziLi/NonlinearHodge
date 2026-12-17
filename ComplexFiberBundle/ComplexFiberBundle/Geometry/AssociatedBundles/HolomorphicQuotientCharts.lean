import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology Classical
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveLifts

universe u

/- Li–Sheng, arXiv:2602.13838v3, associated bundles and Corollary 3.8.
   The effective quotient is presented by its quotient submersion.
   Its local sections are the sections in submersion charts. We derive
   the descended action and the holomorphy of both group operations.
   The same coordinate calculus differentiates the bundle overlaps. -/

section Parameters

variable {M N T : ComplexManifold.{u}}
variable {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

private def InChart (M : ComplexManifold.{u}) (p : V) (x : M.carrier)
    (f : V → M.carrier) : Prop :=
  (∀ᶠ z in 𝓝 p, f z ∈ (frame M x).source) ∧
    ContDiffAt ℂ ∞ (fun z => frame M x (f z)) p

private theorem sameParam {p : V} {x : M.carrier} {f g : V → M.carrier}
    (hf : InChart M p x f) (he : g =ᶠ[𝓝 p] f) : InChart M p x g := by
  constructor
  · filter_upwards [he,hf.1] with z hz hm
    rw [hz]
    exact hm
  · apply hf.2.congr_of_eventuallyEq
    filter_upwards [he] with z hz
    exact congrArg (frame M x) hz

private theorem reparam {p : W} {x : M.carrier} {f : V → M.carrier}
    {k : W → V} (hf : InChart M (k p) x f) (hk : ContDiffAt ℂ ∞ k p) :
    InChart M p x (fun z => f (k z)) :=
  ⟨hk.continuousAt.eventually hf.1,hf.2.comp p hk⟩

private theorem mapParam {p : V} {x : M.carrier} {b : N.carrier}
    {f : V → M.carrier} {k : M.carrier → N.carrier}
    (hf : InChart M p x f) (he : f p = x) (hk : Regular M N x b k) :
    InChart N p b (fun z => k (f z)) := by
  let c : V → M.model := fun z => frame M x (f z)
  have hc : c p = center M x := by
    change frame M x (f p) = _
    rw [he] <;> rfl
  have hd : ContDiffAt ℂ ∞ c p := hf.2
  have hh : InChart N (c p) b (fun z => k (back M x z)) := by
    rw [hc]
    exact hk
  refine sameParam (reparam (p := p) (k := c) hh hd) ?_
  filter_upwards [hf.1] with z hz
  exact congrArg k ((frame M x).left_inv hz).symm

private theorem pairParam {p : V} {x : M.carrier} {y : N.carrier} {b : T.carrier}
    {f : V → M.carrier} {g : V → N.carrier}
    {A : M.carrier → N.carrier → T.carrier}
    (hf : InChart M p x f) (ef : f p = x)
    (hg : InChart N p y g) (eg : g p = y)
    (ha : HolTwo M N T A) (hb : A x y ∈ (frame T b).source) :
    InChart T p b (fun z => A (f z) (g z)) := by
  let c : V → M.model × N.model := fun z => (frame M x (f z),frame N y (g z))
  have hd : ContDiffAt ℂ ∞ c p := hf.2.prodMk hg.2
  have hc : c p = (center M x,center N y) := by
    change (frame M x (f p),frame N y (g p)) = _
    rw [ef,eg] <;> rfl
  have hi : InChart T (c p) b (fun z : M.model × N.model =>
      A (back M x z.1) (back N y z.2)) := by
    rw [hc]
    exact ha x y b hb
  refine sameParam (reparam (p := p) (k := c) hi hd) ?_
  filter_upwards [hf.1,hg.1] with z hz hw
  exact congrArg₂ A ((frame M x).left_inv hz).symm ((frame N y).left_inv hw).symm

theorem regularThrough {x : M.carrier} {b : T.carrier}
    {f : M.carrier → N.carrier} {k : N.carrier → T.carrier}
    (hf : Regular M N x (f x) f) (hk : Regular N T (f x) b k) :
    Regular M T x b (fun t => k (f t)) := by
  have h : InChart N (center M x) (f x) (fun z => f (back M x z)) := hf
  exact mapParam (M := N) (N := T) (k := k) h (by simp only [back_center]) hk

end Parameters

/-- A chart presentation of the complex Lie quotient by the entire
    action kernel. The projection is holomorphic in every target chart.
    The local section equation expresses the quotient submersion. -/
structure EffectiveQuotient (G E Y : ComplexManifold.{u})
    [Group G.carrier] [Group E.carrier] [MulAction G.carrier Y.carrier] where
  hom : G.carrier →* E.carrier
  kernel : ∀ g : G.carrier, hom g = 1 ↔ ∀ y : Y.carrier, g • y = y
  hol : ∀ g b, hom g ∈ (frame E b).source → Regular G E g b (fun t => hom t)
  localSection : ∀ a : E.carrier, ∃ σ : E.carrier → G.carrier,
    Regular E G a (σ a) σ ∧ ∀ᶠ t in 𝓝 a, hom (σ t) = t

namespace EffectiveQuotient

variable {G E Y : ComplexManifold.{u}} [Group G.carrier] [Group E.carrier]
  [MulAction G.carrier Y.carrier] (q : EffectiveQuotient G E Y)

theorem onto : Function.Surjective q.hom := by
  intro a
  obtain ⟨σ,_,hσ⟩ := q.localSection a
  exact ⟨σ a,hσ.self_of_nhds⟩

theorem sameImage (g k : G.carrier) :
    q.hom g = q.hom k ↔ ∀ y : Y.carrier, g • y = k • y := by
  constructor
  · intro he y
    have hz := (q.kernel (k⁻¹*g)).mp (by
      rw [map_mul,map_inv,he,inv_mul_cancel]) y
    rw [mul_smul] at hz
    calc
      g • y = k • (k⁻¹ • (g • y)) := (smul_inv_smul k _).symm
      _ = k • y := by rw [hz]
  · intro h
    have he := (q.kernel (k⁻¹*g)).mpr (by
      intro y
      rw [mul_smul,h y,inv_smul_smul])
    rw [map_mul,map_inv] at he
    calc
      q.hom g = q.hom k * ((q.hom k)⁻¹ * q.hom g) := by
        rw [← mul_assoc,mul_inv_cancel,one_mul]
      _ = q.hom k := by rw [he,mul_one]

def representative (a : E.carrier) : G.carrier := Classical.choose (q.onto a)

theorem representative_spec (a : E.carrier) : q.hom (q.representative a) = a :=
  Classical.choose_spec (q.onto a)

/-- The action is constructed independently of representatives. -/
def action : MulAction E.carrier Y.carrier where
  smul a y := q.representative a • y
  one_smul y := by
    change q.representative 1 • y = y
    exact (q.kernel _).mp (q.representative_spec 1) y
  mul_smul a b y := by
    change q.representative (a*b) • y = q.representative a • (q.representative b • y)
    rw [← mul_smul]
    exact (q.sameImage (q.representative (a*b))
      (q.representative a * q.representative b)).mp (by
        rw [q.representative_spec,map_mul,q.representative_spec,q.representative_spec]) y

theorem agrees (g : G.carrier) (y : Y.carrier) :
    letI : MulAction E.carrier Y.carrier := q.action
    q.hom g • y = g • y := by
  change q.representative (q.hom g) • y = g • y
  exact (q.sameImage _ g).mp (q.representative_spec (q.hom g)) y

private theorem liftParameter {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : E.carrier) (p : V) (k : V → E.model)
    (hk : ContDiffAt ℂ ∞ k p) (h : k p = center E a) :
    ∃ f : V → G.carrier, InChart G p (f p) f ∧ q.hom (f p) = a ∧
      ∀ᶠ z in 𝓝 p, q.hom (f z) = back E a (k z) := by
  obtain ⟨σ,hσ,hs⟩ := q.localSection a
  let f : V → G.carrier := fun z => σ (back E a (k z))
  have hp : f p = σ a := by
    unfold f
    rw [h,back_center]
  have hσ' : InChart G (k p) (σ a) (fun z => σ (back E a z)) := by
    rw [h]
    exact hσ
  refine ⟨f,?_,?_,?_⟩
  · rw [hp]
    exact reparam (p := p) (k := k) hσ' hk
  · rw [hp]
    exact hs.self_of_nhds
  · have hb : ContinuousAt (back E a) (center E a) :=
      (frame E a).symm.continuousAt ((frame E a).map_source (here E a))
    have hs' : ∀ᶠ t in 𝓝 (back E a (center E a)), q.hom (σ t) = t := by
      rw [back_center]
      exact hs
    have ht : Tendsto k (𝓝 p) (𝓝 (center E a)) := by
      rw [← h]
      exact hk.continuousAt
    exact ht.eventually (hb.eventually hs')

/-- The quotient charts give the holomorphic descent criterion. -/
theorem regular_iff_pullback {M : ComplexManifold.{u}} (f : E.carrier → M.carrier) :
    (∀ a, Regular E M a (f a) f) ↔
      ∀ g, Regular G M g (f (q.hom g)) (fun t => f (q.hom t)) := by
  constructor
  · intro h g
    exact regularThrough (M := G) (N := E) (T := M) (x := g)
      (f := fun t => q.hom t) (k := f)
      (q.hol g (q.hom g) (here E _)) (h (q.hom g))
  · intro h a
    obtain ⟨r,hr,h₀,he⟩ := liftParameter q a (center E a) id contDiffAt_id rfl
    have hh := mapParam (M := G) (N := M) (k := fun t => f (q.hom t))
      hr rfl (h (r (center E a)))
    rw [h₀] at hh
    change InChart M (center E a) (f a) (fun z => f (back E a z))
    refine sameParam hh ?_
    filter_upwards [he] with z hz
    exact congrArg f hz.symm

include q in
theorem groupHol (hg : ComplexGroup G) : ComplexGroup E := by
  constructor
  · intro a b c hc
    let p := (center E a,center E b)
    obtain ⟨f,hf,fa,ef⟩ := liftParameter q a p (fun z => z.1) (by fun_prop) rfl
    obtain ⟨g,hg',gb,eg⟩ := liftParameter q b p (fun z => z.2) (by fun_prop) rfl
    have hp := pairParam (M := G) (N := G) (T := G)
      (A := fun x y => x*y) (b := f p * g p)
      hf rfl hg' rfl hg.1 (here G _)
    have hq := q.hol (f p * g p) c (by rw [map_mul,fa,gb]; exact hc)
    have ht := mapParam (M := G) (N := E) (k := fun t => q.hom t) hp rfl hq
    change InChart E p c (fun z => back E a z.1 * back E b z.2)
    refine sameParam ht ?_
    filter_upwards [ef,eg] with z hz hw
    change back E a z.1 * back E b z.2 = q.hom (f z * g z)
    rw [map_mul,hz,hw]
  · intro a c hc
    let p := center E a
    obtain ⟨f,hf,fa,ef⟩ := liftParameter q a p id contDiffAt_id rfl
    have hi := mapParam (M := G) (N := G) (k := fun g => g⁻¹)
      hf rfl (hg.2 (f p) (f p)⁻¹ (here G _))
    have hq := q.hol (f p)⁻¹ c (by rw [map_inv,fa]; exact hc)
    have ht := mapParam (M := G) (N := E) (k := fun t => q.hom t) hi rfl hq
    change InChart E p c (fun z => (back E a z)⁻¹)
    refine sameParam ht ?_
    filter_upwards [ef] with z hz
    change q.hom (f z) = back E a z at hz
    change (back E a z)⁻¹ = q.hom (f z)⁻¹
    rw [map_inv,hz]

/-- Joint holomorphy of the descended action follows by locally
    lifting the group parameter through the quotient submersion. -/
theorem actionHol [MulAction E.carrier Y.carrier] (ha : HolAction G Y)
    (acts : ∀ (g : G.carrier) (y : Y.carrier), q.hom g • y = g • y) :
    HolAction E Y := by
  intro a y b hb
  let p := (center E a,center Y y)
  obtain ⟨f,hf,fa,ef⟩ := liftParameter q a p (fun z => z.1) (by fun_prop) rfl
  have hy : ContDiffAt ℂ ∞ (fun z : E.model × Y.model => z.2) p := by fun_prop
  have ny : ∀ᶠ z in 𝓝 (center Y y), z ∈ (frame Y y).target :=
    (frame Y y).open_target.mem_nhds ((frame Y y).map_source (here Y y))
  have nh := hy.continuousAt.eventually ny
  have hY : InChart Y p y (fun z => back Y y z.2) := by
    constructor
    · filter_upwards [nh] with z hz
      exact (frame Y y).map_target hz
    · apply hy.congr_of_eventuallyEq
      filter_upwards [nh] with z hz
      exact (frame Y y).right_inv hz
  have hy₀ : back Y y p.2 = y := by
    change back Y y (center Y y) = y
    rw [back_center]
  have hm : f p • y ∈ (frame Y b).source := by
    rw [← acts,fa]
    exact hb
  have hp := pairParam (M := G) (N := Y) (T := Y)
    (A := fun g z => g • z) (b := b) hf rfl hY hy₀ ha hm
  change InChart Y p b (fun z => back E a z.1 • back Y y z.2)
  refine sameParam hp ?_
  filter_upwards [ef] with z hz
  change back E a z.1 • back Y y z.2 = f z • back Y y z.2
  rw [← acts,hz]

end EffectiveQuotient

section Differentials

variable {M N K : ComplexManifold.{u}}

theorem restrictions {f : M.carrier → N.carrier → K.carrier}
    (h : HolTwo M N K f) (x : M.carrier) (y : N.carrier) (b : K.carrier)
    (hb : f x y ∈ (frame K b).source) :
    Regular M K x b (fun t => f t y) ∧ Regular N K y b (f x) := by
  have hf := h x y b hb
  have hl : ContDiffAt ℂ ∞ (fun t : M.model => (t,center N y)) (center M x) := by
    fun_prop
  have hr : ContDiffAt ℂ ∞ (fun t : N.model => (center M x,t)) (center N y) := by
    fun_prop
  constructor
  · constructor
    · filter_upwards [hl.continuousAt.eventually hf.1] with t ht
      simpa only [back_center] using ht
    · unfold coord
      simpa only [Function.comp_def,back_center] using hf.2.comp (center M x) hl
  · constructor
    · filter_upwards [hr.continuousAt.eventually hf.1] with t ht
      simpa only [back_center] using ht
    · unfold coord
      simpa only [Function.comp_def,back_center] using hf.2.comp (center N y) hr

theorem jacChain {x : M.carrier} {y : N.carrier} {z : K.carrier}
    {f : M.carrier → N.carrier} {k : N.carrier → K.carrier}
    (hf : Regular M N x y f) (he : f x = y) (hk : Regular N K y z k) :
    jac M K x z (k ∘ f) = (jac N K y z k).comp (jac M N x y f) := by
  have hc : coord M N x y f (center M x) = center N y := by
    unfold coord
    rw [back_center,he] <;> rfl
  have germ : coord M K x z (k ∘ f) =ᶠ[𝓝 (center M x)]
      coord N K y z k ∘ coord M N x y f := by
    filter_upwards [hf.1] with t ht
    change frame K z (k (f (back M x t))) =
      frame K z (k ((frame N y).symm (frame N y (f (back M x t)))))
    rw [(frame N y).left_inv ht]
  have dk : DifferentiableAt ℂ (coord N K y z k) (coord M N x y f (center M x)) := by
    rw [hc]
    exact hk.2.differentiableAt (by simp)
  unfold jac
  rw [germ.fderiv_eq,fderiv_comp _ dk (hf.2.differentiableAt (by simp)),hc]

theorem firstPartial {V W T : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {f : V × W → T} {x : V} {y : W}
    (hf : DifferentiableAt ℂ f (x,y)) (v : V) :
    fderiv ℂ f (x,y) (v,0) = fderiv ℂ (fun t => f (t,y)) x v := by
  have hi : HasFDerivAt (fun t : V => (t,y))
      ((ContinuousLinearMap.id ℂ V).prod (0 : V →L[ℂ] W)) x := by
    apply HasFDerivAt.prodMk
    · apply hasFDerivAt_id
    · apply hasFDerivAt_const
  exact (DFunLike.congr_fun (hf.hasFDerivAt.comp x hi).fderiv v).symm

private theorem secondPartial {V W T : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {f : V × W → T} {x : V} {y : W}
    (hf : DifferentiableAt ℂ f (x,y)) (v : W) :
    fderiv ℂ f (x,y) (0,v) = fderiv ℂ (fun t => f (x,t)) y v := by
  have hi : HasFDerivAt (fun t : W => (x,t))
      ((0 : W →L[ℂ] V).prod (ContinuousLinearMap.id ℂ W)) y := by
    apply HasFDerivAt.prodMk
    · apply hasFDerivAt_const
    · apply hasFDerivAt_id
  exact (DFunLike.congr_fun (hf.hasFDerivAt.comp y hi).fderiv v).symm

def jointCoord (M N K : ComplexManifold.{u}) (f : M.carrier → N.carrier → K.carrier)
    (x : M.carrier) (y : N.carrier) (b : K.carrier) (p : M.model × N.model) : K.model :=
  frame K b (f (back M x p.1) (back N y p.2))

def jointD (M N K : ComplexManifold.{u}) (f : M.carrier → N.carrier → K.carrier)
    (x : M.carrier) (y : N.carrier) (b : K.carrier) :
    (M.model × N.model) →L[ℂ] K.model :=
  fderiv ℂ (jointCoord M N K f x y b) (center M x,center N y)

private theorem jointD_apply {f : M.carrier → N.carrier → K.carrier}
    (h : HolTwo M N K f) (x : M.carrier) (y : N.carrier) (b : K.carrier)
    (hb : f x y ∈ (frame K b).source) (v : M.model) (w : N.model) :
    jointD M N K f x y b (v,w) =
      jac M K x b (fun t => f t y) v + jac N K y b (f x) w := by
  have d : DifferentiableAt ℂ (jointCoord M N K f x y b)
      (center M x,center N y) := (h x y b hb).2.differentiableAt (by simp)
  have hp : (v,w) = (v,(0 : N.model)) + ((0 : M.model),w) := by
    apply Prod.ext <;> simp
  unfold jointD
  rw [hp,map_add,firstPartial d v,secondPartial d w]
  simp only [jointCoord,jac,coord,back_center] <;> rfl

end Differentials

section Overlaps

def overlapMap (S E Z : ComplexManifold.{u})
    (A : E.carrier → Z.carrier → Z.carrier) (g : S.carrier → E.carrier)
    (s : S.carrier) (z w : Z.carrier) (p : S.model × Z.model) : S.model × Z.model :=
  (p.1,frame Z w (A (g (back S s p.1)) (back Z z p.2)))

def changeD {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (E Z : ComplexManifold.{u}) (A : E.carrier → Z.carrier → Z.carrier)
    (g : E.carrier) (z w : Z.carrier) (L : V →L[ℂ] E.model) :
    (V × Z.model) →L[ℂ] Z.model :=
  (jointD E Z Z A g z w).comp
    ((L.comp (ContinuousLinearMap.fst ℂ V Z.model)).prod
      (ContinuousLinearMap.snd ℂ V Z.model))

def overlapD (S E Z : ComplexManifold.{u})
    (A : E.carrier → Z.carrier → Z.carrier) (g : S.carrier → E.carrier)
    (s : S.carrier) (z w : Z.carrier) :
    (S.model × Z.model) →L[ℂ] (S.model × Z.model) :=
  (ContinuousLinearMap.fst ℂ S.model Z.model).prod
    (changeD E Z A (g s) z w (jac S E s (g s) g))

theorem overlapCalculus {S E Z : ComplexManifold.{u}}
    {A : E.carrier → Z.carrier → Z.carrier} {g : S.carrier → E.carrier}
    {s : S.carrier} {z w : Z.carrier}
    (h : HolTwo E Z Z A) (hg : Regular S E s (g s) g)
    (hw : A (g s) z ∈ (frame Z w).source) :
    (∀ᶠ p in 𝓝 (center S s,center Z z),
      A (g (back S s p.1)) (back Z z p.2) ∈ (frame Z w).source) ∧
    ContDiffAt ℂ ∞ (overlapMap S E Z A g s z w) (center S s,center Z z) ∧
    HasFDerivAt (overlapMap S E Z A g s z w)
      (overlapD S E Z A g s z w) (center S s,center Z z) := by
  let p₀ := (center S s,center Z z)
  let F := coord S E s (g s) g
  let T : S.model × Z.model → E.model × Z.model := fun p => (F p.1,p.2)
  let a := jointCoord E Z Z A (g s) z w
  let V : S.model × Z.model → Z.model :=
    fun p => frame Z w (A (g (back S s p.1)) (back Z z p.2))
  have h₁ : ContDiffAt ℂ ∞ (fun p : S.model × Z.model => p.1) p₀ := by fun_prop
  have h₂ : ContDiffAt ℂ ∞ (fun p : S.model × Z.model => p.2) p₀ := by fun_prop
  have hf : ContDiffAt ℂ ∞ F ((fun p : S.model × Z.model => p.1) p₀) := hg.2
  have ht : ContDiffAt ℂ ∞ T p₀ := (hf.comp p₀ h₁).prodMk h₂
  have hc : T p₀ = (center E (g s),center Z z) := by
    change (coord S E s (g s) g (center S s),center Z z) = _
    unfold coord
    rw [back_center] <;> rfl
  have hA := h (g s) z w hw
  have ha : ContDiffAt ℂ ∞ a (T p₀) := by
    rw [hc]
    exact hA.2
  have htend : Tendsto T (𝓝 p₀) (𝓝 (center E (g s),center Z z)) := by
    rw [← hc]
    exact ht.continuousAt
  have hi : ∀ᶠ p in 𝓝 p₀, back E (g s) (F p.1) = g (back S s p.1) := by
    filter_upwards [h₁.continuousAt.eventually hg.1] with p hp
    exact (frame E (g s)).left_inv hp
  have hv : V =ᶠ[𝓝 p₀] a ∘ T := by
    filter_upwards [hi] with p hp
    change frame Z w (A (g (back S s p.1)) (back Z z p.2)) =
      frame Z w (A (back E (g s) (F p.1)) (back Z z p.2))
    rw [hp]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hi,htend.eventually hA.1] with p hp hp'
    change A (back E (g s) (F p.1)) (back Z z p.2) ∈ (frame Z w).source at hp'
    rw [hp] at hp'
    exact hp'
  · have hV : ContDiffAt ℂ ∞ V p₀ := (ha.comp p₀ ht).congr_of_eventuallyEq hv
    exact h₁.prodMk hV
  · have d₁ : HasFDerivAt (fun p : S.model × Z.model => p.1)
        (ContinuousLinearMap.fst ℂ S.model Z.model) p₀ :=
      (ContinuousLinearMap.fst ℂ S.model Z.model).hasFDerivAt
    have d₂ : HasFDerivAt (fun p : S.model × Z.model => p.2)
        (ContinuousLinearMap.snd ℂ S.model Z.model) p₀ :=
      (ContinuousLinearMap.snd ℂ S.model Z.model).hasFDerivAt
    have dF : HasFDerivAt F (jac S E s (g s) g)
        ((fun p : S.model × Z.model => p.1) p₀) :=
      (hf.differentiableAt (by simp)).hasFDerivAt
    have dT : HasFDerivAt T
        (((jac S E s (g s) g).comp (ContinuousLinearMap.fst ℂ S.model Z.model)).prod
          (ContinuousLinearMap.snd ℂ S.model Z.model)) p₀ :=
      (dF.comp p₀ d₁).prodMk d₂
    have da : HasFDerivAt a (jointD E Z Z A (g s) z w) (T p₀) := by
      rw [hc]
      exact (hA.2.differentiableAt (by simp)).hasFDerivAt
    have dV : HasFDerivAt V (changeD E Z A (g s) z w (jac S E s (g s) g)) p₀ :=
      (da.comp p₀ dT).congr_of_eventuallyEq hv
    exact d₁.prodMk dV

/-- The actual vertical component of the differential of a product overlap. -/
def verticalD (S E Z : ComplexManifold.{u})
    (A : E.carrier → Z.carrier → Z.carrier) (g : S.carrier → E.carrier)
    (s : S.carrier) (z w : Z.carrier) : (S.model × Z.model) →L[ℂ] Z.model :=
  (ContinuousLinearMap.snd ℂ S.model Z.model).comp
    (fderiv ℂ (overlapMap S E Z A g s z w) (center S s,center Z z))

theorem verticalD_apply {S E Z : ComplexManifold.{u}}
    {A : E.carrier → Z.carrier → Z.carrier} {g : S.carrier → E.carrier}
    {s : S.carrier} {z w : Z.carrier}
    (h : HolTwo E Z Z A) (hg : Regular S E s (g s) g)
    (hw : A (g s) z ∈ (frame Z w).source) (v : S.model) (u : Z.model) :
    verticalD S E Z A g s z w (v,u) =
      jac E Z (g s) w (fun a => A a z) (jac S E s (g s) g v) +
      jac Z Z z w (A (g s)) u := by
  unfold verticalD
  rw [(overlapCalculus h hg hw).2.2.fderiv]
  exact jointD_apply h (g s) z w hw (jac S E s (g s) g v) u

end Overlaps
end ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveLifts
end