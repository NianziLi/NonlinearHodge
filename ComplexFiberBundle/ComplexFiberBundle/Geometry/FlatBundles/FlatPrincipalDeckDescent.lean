import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Group.Basic
import ComplexFiberBundle.Geometry.FlatBundles.FlatHorizontalAtlas
import ComplexFiberBundle.Geometry.HiggsBundles.AdmissibleFlatMorphism

/-!
Li–Sheng, arXiv:2602.13838v3, §3.2, opening step of the proof of
Lemma 3.23, using the suspension construction of Theorem 3.21.

We use the flat atlas presentation of a principal bundle. Its ordinary
total space is the total space of the bundle core. The project's
horizontal covering gives the same points with discrete transverse
coordinates. Lifting through this covering implements continuation
along paths and independence under homotopies.

The comparison below is a homeomorphism of the actual orbit quotient.
Its formulas in both directions in flat charts exhibit the fixed left
translations that identify the principal actions and horizontal plaques.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Set Filter Topology TopologicalSpace
open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.NonlinearHarmonicMetrics.Definition520

namespace NzLean.HolomorphicConnections.FlatPrincipalDeckDescent

/-- Additive periods compute the first complex Betti number of a surface. -/
def periodSpace (Γ : Type) [Group Γ] : Submodule ℂ (Γ → ℂ) where
  carrier := {f | ∀ a b : Γ, f (a * b) = f a + f b}
  zero_mem' := by
    intro a b
    exact (zero_add (0 : ℂ)).symm
  add_mem' := by
    intro f g hf hg a b
    change f (a * b) + g (a * b) = (f a + g a) + (f b + g b)
    rw [hf a b, hg a b, add_add_add_comm]
  smul_mem' := by
    intro c f hf a b
    change c • f (a * b) = c • f a + c • f b
    rw [hf a b, smul_add]

private theorem preimageNear {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} (hf : ContinuousAt f x) {V : Set Y}
    (hV : V ∈ 𝓝 (f x)) : f ⁻¹' V ∈ 𝓝 x := by
  have h : Tendsto f (𝓝 x) (𝓝 (f x)) := hf
  exact h.eventually (show ∀ᶠ y in 𝓝 (f x), y ∈ V from hV)

/-- The local disks of the surface lift to local disks of its cover. -/
private theorem coverLocallyPathConnected {B E : Type} [TopologicalSpace B]
    [ChartedSpace ℂ B] [TopologicalSpace E] {p : E → B}
    (hp : IsCoveringMap p) : LocallyPathConnectedSpace E := by
  constructor
  intro x
  constructor
  intro U
  constructor
  · intro hU
    obtain ⟨e, he, _⟩ := hp.isLocalHomeomorph x
    let t := e.trans (chartAt ℂ (e x))
    have hx : x ∈ t.source := ⟨he, mem_chart_source ℂ (e x)⟩
    have ht := t.map_source hx
    have hu : t.symm ⁻¹' U ∈ 𝓝 (t x) := by
      apply preimageNear (t.continuousAt_symm ht)
      rwa [t.left_inv hx]
    obtain ⟨W, ⟨hw, hc⟩, hs⟩ := (path_connected_basis (t x)).mem_iff.mp
      (inter_mem (t.open_target.mem_nhds ht) hu)
    refine ⟨t.symm '' W, ⟨?_, ?_⟩, ?_⟩
    · have hv := preimageNear (t.continuousAt hx) hw
      filter_upwards [t.open_source.mem_nhds hx, hv] with y hy hy'
      exact ⟨t y, hy', t.left_inv hy⟩
    · refine ⟨t.symm (t x), ⟨t x, mem_of_mem_nhds hw, rfl⟩, ?_⟩
      rintro _ ⟨w, hw', rfl⟩
      obtain ⟨γ, hγ⟩ := hc.joinedIn (t x) (mem_of_mem_nhds hw) w hw'
      have hr : Set.range γ ⊆ t.target := by
        rintro _ ⟨a, rfl⟩
        exact (hs (hγ a)).1
      exact ⟨γ.map' (t.continuousOn_symm.mono hr), fun a => ⟨γ a, hγ a, rfl⟩⟩
    · rintro _ ⟨w, hw', rfl⟩
      exact (hs hw').2
  · rintro ⟨W, ⟨hw, _⟩, hs⟩
    exact mem_of_superset hw hs

private theorem liftCover {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {q : X → B} (hq : IsCoveringMap q) (f : ContinuousMap A B)
    (a : A) (v : X) (hv : q v = f a) :
    ∃! l : ContinuousMap A X, l a = v ∧ q ∘ l = f := by
  apply hq.existsUnique_continuousMap_lifts
  exact hv

/-- The group of homeomorphisms over the base, with composition as product. -/
def deckGroup {B E : Type} [TopologicalSpace E] (p : E → B) : Subgroup (E ≃ₜ E) where
  carrier := {d | ∀ x, p (d x) = p x}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    change p (a.symm x) = p x
    exact (ha (a.symm x)).symm.trans (congrArg p (a.apply_symm_apply x))

section Deck

variable {B E Γ : Type} [TopologicalSpace E] [Group Γ] {p : E → B}

/-- Evaluation of the specified left deck action. -/
def deckEval (D : Γ ≃* deckGroup p) (γ : Γ) (x : E) : E := (D γ).val x

private theorem deck_one (D : Γ ≃* deckGroup p) (x : E) : deckEval D 1 x = x :=
  congrArg (fun k : deckGroup p => k.val x) (map_one D)

private theorem deck_mul (D : Γ ≃* deckGroup p) (a b : Γ) (x : E) :
    deckEval D (a * b) x = deckEval D a (deckEval D b x) :=
  congrArg (fun k : deckGroup p => k.val x) (map_mul D a b)

private theorem deck_over (D : Γ ≃* deckGroup p) (γ : Γ) (x : E) :
    p (deckEval D γ x) = p x := (D γ).property x

/-- Two lifts of the same base point differ by a deck transformation.
The inverse transformation is obtained by lifting in the reverse direction. -/
private theorem deck_transitive [TopologicalSpace B] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hp : IsCoveringMap p) (D : Γ ≃* deckGroup p)
    {x y : E} (h : p x = p y) : ∃ γ : Γ, deckEval D γ x = y := by
  let f : ContinuousMap E B := ⟨p, hp.continuous⟩
  obtain ⟨a, ⟨ha, hpa⟩, _⟩ := liftCover hp f x y h.symm
  obtain ⟨b, ⟨hb, hpb⟩, _⟩ := liftCover hp f y x h
  have fixed (z : E) (l : ContinuousMap E E) (hz : l z = z)
      (hl : ∀ w, p (l w) = p w) : ∀ w, l w = w := by
    have he : l = ContinuousMap.id E :=
      (liftCover hp f z z rfl).unique ⟨hz, funext hl⟩ ⟨rfl, rfl⟩
    exact fun w => congrArg (fun k : ContinuousMap E E => k w) he
  have hba : (b.comp a) x = x := by
    change b (a x) = x
    rw [ha, hb]
  have hab : (a.comp b) y = y := by
    change a (b y) = y
    rw [hb, ha]
  let k : E ≃ₜ E :=
    { toFun := a
      invFun := b
      left_inv := fixed x (b.comp a) hba
        (fun w => (congrFun hpb (a w)).trans (congrFun hpa w))
      right_inv := fixed y (a.comp b) hab
        (fun w => (congrFun hpa (b w)).trans (congrFun hpb w))
      continuous_toFun := a.continuous
      continuous_invFun := b.continuous }
  let d : deckGroup p := ⟨k, fun w => congrFun hpa w⟩
  obtain ⟨γ, hγ⟩ := D.surjective d
  exact ⟨γ, (congrArg (fun t : deckGroup p => t.val x) hγ).trans ha⟩

variable {G : Type} [Group G]

/-- The same group element acts on the cover and by left multiplication
on the fiber. The relation is oriented from the first pair to the second. -/
def diagonal (D : Γ ≃* deckGroup p) (ρ : Γ →* G) : Setoid (E × G) where
  r a b := ∃ γ : Γ, deckEval D γ a.1 = b.1 ∧ ρ γ * a.2 = b.2
  iseqv := {
    refl := fun a => ⟨1, deck_one D a.1, by rw [map_one, one_mul]⟩
    symm := by
      rintro a b ⟨γ, hx, hg⟩
      refine ⟨γ⁻¹, ?_, ?_⟩
      · rw [← hx, ← deck_mul, inv_mul_cancel, deck_one]
      · rw [map_inv, ← hg, inv_mul_cancel_left]
    trans := by
      rintro a b c ⟨γ, hx, hg⟩ ⟨δ, hy, hk⟩
      refine ⟨δ * γ, ?_, ?_⟩
      · rw [deck_mul, hx, hy]
      · rw [map_mul, mul_assoc, hg, hk] }

def orbitPoint (D : Γ ≃* deckGroup p) (ρ : Γ →* G) (x : E) (h : G) :
    Quotient (diagonal D ρ) := Quotient.mk _ (x, h)

def orbitBase (D : Γ ≃* deckGroup p) (ρ : Γ →* G) : Quotient (diagonal D ρ) → B :=
  Quotient.lift (fun z : E × G => p z.1) (by
    rintro a b ⟨γ, hx, _⟩
    exact (deck_over D γ a.1).symm.trans (congrArg p hx))

def orbitRight (D : Γ ≃* deckGroup p) (ρ : Γ →* G)
    (q : Quotient (diagonal D ρ)) (h : G) : Quotient (diagonal D ρ) :=
  Quotient.liftOn q (fun z => orbitPoint D ρ z.1 (z.2 * h)) (by
    rintro a b ⟨γ, hx, hg⟩
    apply Quotient.sound
    exact ⟨γ, hx, (mul_assoc (ρ γ) a.2 h).symm.trans
      (congrArg (fun k : G => k * h) hg)⟩)

end Deck

private theorem everywhere {X Y : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → Y) (h : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) (x y : X) : f x = f y := by
  let U : Set X := {z | f x = f z}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [h z] with w hw
    exact (show f x = f z from hz).trans hw.symm
  have hv : IsOpen Uᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [h z] with w hw
    intro he
    exact hz ((show f x = f w from he).trans hw)
  apply Classical.byContradiction
  intro hn
  have hc : IsPreconnected (univ : Set X) := isPreconnected_univ
  obtain ⟨z, hz⟩ := hc U Uᶜ hu hv (fun w _ => Classical.em (w ∈ U))
    ⟨x, mem_univ _, rfl⟩ ⟨y, mem_univ _, hn⟩
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and] at hz
  exact hz.2 hz.1

section Charts

variable {ι B G E : Type} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  (Z : FiberBundleCore ι B G)

/-- Right-equivariance of the changes of principal charts. Together with
`Flat Z` this says that the changes are locally fixed left translations. -/
def PrincipalChanges : Prop :=
  ∀ i j (b : B), b ∈ Z.baseSet i ∩ Z.baseSet j → ∀ a h : G,
    Z.coordChange i j b (a * h) = Z.coordChange i j b a * h

def fiberValue (v : Z.TotalSpace) : G := v.2

def actRight (v : Z.TotalSpace) (h : G) : Z.TotalSpace :=
  ⟨v.1, fiberValue Z v * h⟩

def difference (v w : Z.TotalSpace) : G := (fiberValue Z v)⁻¹ * fiberValue Z w

private theorem right_one (v : Z.TotalSpace) : actRight Z v 1 = v := by
  rcases v with ⟨b, a⟩
  exact congrArg (fun g : G => (⟨b, g⟩ : Z.TotalSpace)) (@mul_one G inferInstance a)

private theorem right_assoc (v : Z.TotalSpace) (a b : G) :
    actRight Z (actRight Z v a) b = actRight Z v (a * b) :=
  congrArg (fun g : G => (⟨v.1, g⟩ : Z.TotalSpace)) (mul_assoc (fiberValue Z v) a b)

private theorem right_injective (v : Z.TotalSpace) : Function.Injective (actRight Z v) := by
  intro a b h
  have he : fiberValue Z v * a = fiberValue Z v * b := congrArg (fiberValue Z) h
  exact mul_left_cancel he

private theorem difference_spec {v w : Z.TotalSpace} (h : Z.proj v = Z.proj w) :
    actRight Z v (difference Z v w) = w := by
  rcases v with ⟨b, a⟩
  rcases w with ⟨b', a'⟩
  change b = b' at h
  subst b'
  exact congrArg (fun g : G => (⟨b, g⟩ : Z.TotalSpace))
    (@mul_inv_cancel_left G inferInstance a a')

private theorem right_label (hP : PrincipalChanges Z) (i : ι) (v : Z.TotalSpace)
    (h : Z.proj v ∈ Z.baseSet i) (g : G) :
    (Z.localTriv i (actRight Z v g)).2 = (Z.localTriv i v).2 * g :=
  hP (Z.indexAt v.1) i v.1 ⟨Z.mem_baseSet_at v.1, h⟩ (fiberValue Z v) g

private theorem difference_chart (hP : PrincipalChanges Z) (i : ι)
    {v w : Z.TotalSpace} (h : Z.proj v = Z.proj w) (hi : Z.proj v ∈ Z.baseSet i) :
    difference Z v w = (Z.localTriv i v).2⁻¹ * (Z.localTriv i w).2 := by
  have he : (Z.localTriv i w).2 = (Z.localTriv i v).2 * difference Z v w :=
    (congrArg (fun z => (Z.localTriv i z).2) (difference_spec Z h)).symm.trans
      (right_label Z hP i v hi (difference Z v w))
  rw [he, inv_mul_cancel_left]

variable [TopologicalSpace E]

/-- A section of the pullback is horizontal precisely when its transverse
coordinate is locally fixed in each flat trivialization. -/
def HorizontalSection (p : E → B) (σ : E → Z.TotalSpace) : Prop :=
  (∀ x, Z.proj (σ x) = p x) ∧
  ∀ i x, p x ∈ Z.baseSet i →
    ∀ᶠ y in 𝓝 x, (Z.localTriv i (σ y)).2 = (Z.localTriv i (σ x)).2

variable {p : E → B}

omit [Group G] in
/-- Lift the covering projection to the horizontal covering through the
prescribed bundle point. The lifting theorem supplies path independence. -/
private theorem horizontalLift [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (flat : Flat Z) (hp : IsCoveringMap p) (x₀ : E) (u : Z.TotalSpace)
    (hu : Z.proj u = p x₀) :
    ∃ σ : E → Z.TotalSpace, σ x₀ = u ∧ HorizontalSection Z p σ := by
  let W := horizontalCore Z flat
  let e := originalPoints Z flat
  let f : ContinuousMap E B := ⟨p, hp.continuous⟩
  have hv : W.proj (e.symm u) = f x₀ := hu
  obtain ⟨l, ⟨h₀, hl⟩, _⟩ :=
    liftCover (horizontal_isCoveringMap Z flat) f x₀ (e.symm u) hv
  have hb (x : E) : W.proj (l x) = p x := congrFun hl x
  refine ⟨fun x => e (l x), (congrArg e h₀).trans (e.apply_symm_apply u), ?_⟩
  refine ⟨hb, ?_⟩
  intro i x hx
  have hx' : l x ∈ (W.localTriv i).source := by
    change W.proj (l x) ∈ Z.baseSet i
    rw [hb]
    exact hx
  let r (y : E) : Plaque G := (W.localTriv i (l y)).2
  have hc : ContinuousAt (fun y => W.localTriv i (l y)) x :=
    ((W.localTriv i).toOpenPartialHomeomorph.continuousAt hx').comp
      l.continuous.continuousAt
  have hd : Tendsto r (𝓝 x) (𝓝 (r x)) := hc.snd
  have hr : ∀ᶠ a in 𝓝 (r x), a = r x :=
    (isOpen_discrete ({r x} : Set (Plaque G))).mem_nhds rfl
  filter_upwards [hd.eventually hr] with y hy
  exact congrArg (fun a : Plaque G => a.point) hy

private theorem near_chart (hP : PrincipalChanges Z) (hp : IsCoveringMap p)
    (σ : E → Z.TotalSpace) (hs : HorizontalSection Z p σ)
    (i : ι) (x : E) (hx : p x ∈ Z.baseSet i) :
    ∀ᶠ y in 𝓝 x, ∀ h : G,
      actRight Z (σ y) h ∈ (Z.localTriv i).source ∧
      Z.localTriv i (actRight Z (σ y) h) = (p y, (Z.localTriv i (σ x)).2 * h) := by
  have hn : ∀ᶠ y in 𝓝 x, p y ∈ Z.baseSet i :=
    ((Z.isOpen_baseSet i).preimage hp.continuous).mem_nhds
      (show x ∈ p ⁻¹' Z.baseSet i from hx)
  filter_upwards [hn, hs.2 i x hx] with y hy he
  have hb : Z.proj (σ y) ∈ Z.baseSet i := by
    rw [hs.1]
    exact hy
  intro h
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · exact hb
  · exact hs.1 y
  · exact (right_label Z hP i (σ y) hb h).trans
      (congrArg (fun g : G => g * h) he)

/-- Compute the deck multiplier in a common flat chart. Both labels are
locally fixed, so connectedness makes the multiplier independent of x. -/
private theorem representation {Γ : Type} [Group Γ] [PreconnectedSpace E]
    (hP : PrincipalChanges Z) (hp : IsCoveringMap p) (D : Γ ≃* deckGroup p)
    (σ : E → Z.TotalSpace) (hs : HorizontalSection Z p σ) (x₀ : E) :
    ∃ ρ : Γ →* G, ∀ γ x, actRight Z (σ (deckEval D γ x)) (ρ γ) = σ x := by
  let c (γ : Γ) (x : E) := difference Z (σ (deckEval D γ x)) (σ x)
  have hb (γ : Γ) (x : E) : Z.proj (σ (deckEval D γ x)) = p x :=
    (hs.1 _).trans (deck_over D γ x)
  have hc (γ : Γ) (x : E) (i : ι) (hi : p x ∈ Z.baseSet i) :
      c γ x = (Z.localTriv i (σ (deckEval D γ x))).2⁻¹ * (Z.localTriv i (σ x)).2 := by
    apply difference_chart Z hP i ((hb γ x).trans (hs.1 x).symm)
    rw [hb]
    exact hi
  have hn (γ : Γ) (x : E) : ∀ᶠ y in 𝓝 x, c γ y = c γ x := by
    let i := Z.indexAt (p x)
    have hi : p x ∈ Z.baseSet i := Z.mem_baseSet_at _
    have hj : p (deckEval D γ x) ∈ Z.baseSet i := by
      rw [deck_over (p := p) D γ x]
      exact hi
    have hd : Tendsto (deckEval D γ) (𝓝 x) (𝓝 (deckEval D γ x)) :=
      (D γ).val.continuous.continuousAt
    have hu : ∀ᶠ y in 𝓝 x, p y ∈ Z.baseSet i :=
      ((Z.isOpen_baseSet i).preimage hp.continuous).mem_nhds
        (show x ∈ p ⁻¹' Z.baseSet i from hi)
    filter_upwards [hu, hs.2 i x hi, hd.eventually (hs.2 i _ hj)] with y hy h₁ h₂
    rw [hc γ y i hy, hc γ x i hi, h₂, h₁]
  let r (γ : Γ) := c γ x₀
  have he (γ : Γ) (x : E) : actRight Z (σ (deckEval D γ x)) (r γ) = σ x := by
    have hh : r γ = c γ x := everywhere (c γ) (hn γ) x₀ x
    rw [hh]
    exact difference_spec Z ((hb γ x).trans (hs.1 x).symm)
  have h1 : r 1 = 1 := by
    apply right_injective Z (σ x₀)
    have h := he 1 x₀
    rw [deck_one] at h
    exact h.trans (right_one Z (σ x₀)).symm
  have hm (a b : Γ) : r (a * b) = r a * r b := by
    apply right_injective Z (σ (deckEval D (a * b) x₀))
    rw [he, deck_mul, ← right_assoc, he, he]
  exact ⟨{ toFun := r, map_one' := h1, map_mul' := hm }, he⟩

end Charts

/-- A map locally expressed in a target chart by an open continuous map
identifies the neighborhood filter at each point with that of its image. -/
private theorem chartNeighborhood {X Y W : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] (F : X → Y) (x : X)
    (e : OpenPartialHomeomorph Y W) (m : X → W) (hm : Continuous m)
    (ho : IsOpenMap m)
    (h : ∀ᶠ z in 𝓝 x, F z ∈ e.source ∧ e (F z) = m z) (U : Set Y) :
    U ∈ 𝓝 (F x) ↔ F ⁻¹' U ∈ 𝓝 x := by
  have hx := h.self_of_nhds
  constructor
  · intro hu
    have hv : e.symm ⁻¹' U ∈ 𝓝 (m x) := by
      rw [← hx.2]
      apply preimageNear (e.continuousAt_symm (e.map_source hx.1))
      rwa [e.left_inv hx.1]
    have hw := preimageNear (show ContinuousAt m x from hm.continuousAt) hv
    filter_upwards [h, hw] with z hz hz'
    change e.symm (m z) ∈ U at hz'
    rw [← hz.2, e.left_inv hz.1] at hz'
    exact hz'
  · intro hu
    have hw : {z | F z ∈ U ∧ F z ∈ e.source ∧ e (F z) = m z} ∈ 𝓝 x := by
      filter_upwards [hu, h] with z hz hz'
      exact ⟨hz, hz'⟩
    obtain ⟨V, hs, hop, hxV⟩ := mem_nhds_iff.mp hw
    have hv : m '' V ∈ 𝓝 (e (F x)) := by
      rw [hx.2]
      exact (ho V hop).mem_nhds ⟨x, hxV, rfl⟩
    have he := preimageNear (e.continuousAt hx.1) hv
    filter_upwards [e.open_source.mem_nhds hx.1, he] with y hy hy'
    obtain ⟨z, hz, hzy⟩ := hy'
    have hz' := hs hz
    have eq : F z = y := (e.left_inv hz'.2.1).symm.trans
      ((congrArg e.symm (hz'.2.2.trans hzy)).trans (e.left_inv hy))
    rw [← eq]
    exact hz'.1

private theorem quotientHomeomorphism {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (r : Setoid X) (F : X → Y) (onto : Function.Surjective F)
    (fib : ∀ a b, r.r a b ↔ F a = F b)
    (nb : ∀ x (U : Set Y), U ∈ 𝓝 (F x) ↔ F ⁻¹' U ∈ 𝓝 x) :
    ∃ e : Quotient r ≃ₜ Y, ∀ x, e (Quotient.mk r x) = F x := by
  let f : Quotient r → Y := Quotient.lift F (fun a b h => (fib a b).mp h)
  have hi : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        intro h
        exact Quotient.sound ((fib x y).mpr h)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := onto y
    exact ⟨Quotient.mk r x, hx⟩
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  have test (U : Set Y) : IsOpen U ↔ IsOpen (F ⁻¹' U) := by
    constructor
    · intro hu
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact (nb x U).mp (hu.mem_nhds hx)
    · intro hu
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      obtain ⟨x, rfl⟩ := onto y
      exact (nb x U).mpr (hu.mem_nhds (show x ∈ F ⁻¹' U from hy))
  have hc : Continuous e := by
    rw [continuous_def]
    intro U hu
    change IsOpen (F ⁻¹' U)
    exact (test U).mp hu
  have hc' : Continuous e.symm := by
    rw [continuous_def]
    intro V hv
    apply (test (e.symm ⁻¹' V)).mpr
    have he : F ⁻¹' (e.symm ⁻¹' V) = (Quotient.mk r) ⁻¹' V := by
      apply Set.ext
      intro x
      change e.symm (e (Quotient.mk r x)) ∈ V ↔ Quotient.mk r x ∈ V
      rw [e.symm_apply_apply]
    rw [he]
    exact hv
  exact ⟨⟨e, hc, hc'⟩, fun _ => rfl⟩

section Comparison

variable {ι B E Γ G : Type} [TopologicalSpace B] [TopologicalSpace E]
  [Group Γ] [Group G] [TopologicalSpace G] {p : E → B}
  (Z : FiberBundleCore ι B G)

/-- A flat principal isomorphism in integrated connection coordinates.
The third clause gives both local chart formulas for any chosen lift.
The last clause checks horizontality in both directions for all continuous
base parametrizations. The trivial product connection has locally fixed
second coordinate. -/
def FlatPrincipalIso (D : Γ ≃* deckGroup p) (ρ : Γ →* G)
    (Φ : Quotient (diagonal D ρ) ≃ₜ Z.TotalSpace) : Prop :=
  (∀ q, Z.proj (Φ q) = orbitBase D ρ q) ∧
  (∀ q h, Φ (orbitRight D ρ q h) = actRight Z (Φ q) h) ∧
  (∀ i x, p x ∈ Z.baseSet i → ∃ c : G, ∀ᶠ y in 𝓝 x,
    (∀ h : G, Z.localTriv i (Φ (orbitPoint D ρ y h)) = (p y, c * h)) ∧
    ∀ v : Z.TotalSpace, Z.proj v = p y →
      Φ.symm v = orbitPoint D ρ y (c⁻¹ * (Z.localTriv i v).2)) ∧
  ∀ (T : Type) [TopologicalSpace T] (l : T → E), Continuous l → ∀ k : T → G,
    HorizontalSection Z (p ∘ l) (fun t => Φ (orbitPoint D ρ (l t) (k t))) ↔
      ∀ t, ∀ᶠ w in 𝓝 t, k w = k t

private theorem comparison [IsTopologicalGroup G] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hP : PrincipalChanges Z) (hp : IsCoveringMap p)
    (onto : Function.Surjective p) (D : Γ ≃* deckGroup p) (σ : E → Z.TotalSpace)
    (hs : HorizontalSection Z p σ) (ρ : Γ →* G)
    (hρ : ∀ γ x, actRight Z (σ (deckEval D γ x)) (ρ γ) = σ x) :
    ∃ Φ : Quotient (diagonal D ρ) ≃ₜ Z.TotalSpace,
      (∀ x h, Φ (orbitPoint D ρ x h) = actRight Z (σ x) h) ∧
      FlatPrincipalIso Z D ρ Φ := by
  let F (a : E × G) := actRight Z (σ a.1) a.2
  have surj : Function.Surjective F := by
    intro v
    obtain ⟨x, hx⟩ := onto (Z.proj v)
    exact ⟨(x, difference Z (σ x) v), difference_spec Z ((hs.1 x).trans hx)⟩
  have fib (a b : E × G) : (diagonal D ρ).r a b ↔ F a = F b := by
    have move (γ : Γ) (hγ : deckEval D γ a.1 = b.1) :
        actRight Z (σ b.1) (ρ γ * a.2) = F a := by
      change actRight Z (σ b.1) (ρ γ * a.2) = actRight Z (σ a.1) a.2
      rw [← hγ, ← right_assoc, hρ]
    constructor
    · rintro ⟨γ, hγ, hg⟩
      exact (move γ hγ).symm.trans (congrArg (actRight Z (σ b.1)) hg)
    · intro h
      have he : p a.1 = p b.1 := (hs.1 a.1).symm.trans
        ((congrArg Z.proj h).trans (hs.1 b.1))
      obtain ⟨γ, hγ⟩ := deck_transitive hp D he
      exact ⟨γ, hγ, right_injective Z (σ b.1) ((move γ hγ).trans h)⟩
  have nb (a : E × G) (U : Set Z.TotalSpace) :
      U ∈ 𝓝 (F a) ↔ F ⁻¹' U ∈ 𝓝 a := by
    let i := Z.indexAt (p a.1)
    have hi : p a.1 ∈ Z.baseSet i := Z.mem_baseSet_at _
    let L : G ≃ₜ G := Homeomorph.mulLeft ((Z.localTriv i (σ a.1)).2)
    have hm : Continuous (Prod.map p L) :=
      (hp.continuous.comp continuous_fst).prodMk (L.continuous.comp continuous_snd)
    have ho : IsOpenMap (Prod.map p L) := hp.isLocalHomeomorph.isOpenMap.prodMap L.isOpenMap
    refine chartNeighborhood F a (Z.localTriv i).toOpenPartialHomeomorph
      (Prod.map p L) hm ho ?_ U
    have ht : Tendsto (fun b : E × G => b.1) (𝓝 a) (𝓝 a.1) :=
      continuous_fst.continuousAt
    filter_upwards [ht.eventually (near_chart Z hP hp σ hs i a.1 hi)] with b hb
    exact hb b.2
  obtain ⟨Φ, hΦ'⟩ := quotientHomeomorphism (diagonal D ρ) F surj fib nb
  have hΦ (x : E) (h : G) : Φ (orbitPoint D ρ x h) = actRight Z (σ x) h :=
    hΦ' (x, h)
  refine ⟨Φ, hΦ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      change Z.proj (Φ (orbitPoint D ρ a.1 a.2)) = p a.1
      rw [hΦ]
      exact hs.1 a.1
  · intro q h
    induction q using Quotient.inductionOn with
    | h a =>
      change Φ (orbitPoint D ρ a.1 (a.2 * h)) =
        actRight Z (Φ (orbitPoint D ρ a.1 a.2)) h
      rw [hΦ, hΦ, right_assoc]
  · intro i x hx
    let c : G := (Z.localTriv i (σ x)).2
    refine ⟨c, ?_⟩
    filter_upwards [near_chart Z hP hp σ hs i x hx] with y hy
    constructor
    · intro h
      rw [hΦ]
      exact (hy h).2
    · intro v hv
      let k := difference Z (σ y) v
      have hk : actRight Z (σ y) k = v := difference_spec Z ((hs.1 y).trans hv.symm)
      have hc : (Z.localTriv i v).2 = c * k :=
        (congrArg (fun w => (Z.localTriv i w).2) hk).symm.trans
          (congrArg Prod.snd (hy k).2)
      apply Φ.injective
      rw [Φ.apply_symm_apply, hΦ, hc, inv_mul_cancel_left, hk]
  · intro T inst l hl k
    let W (t : T) := Φ (orbitPoint D ρ (l t) (k t))
    have hb (t : T) : Z.proj (W t) = (p ∘ l) t := by
      unfold W
      rw [hΦ]
      exact hs.1 (l t)
    have label (i : ι) (t : T) (ht : (p ∘ l) t ∈ Z.baseSet i) :
        ∀ᶠ w in 𝓝 t, (Z.localTriv i (W w)).2 = (Z.localTriv i (σ (l t))).2 * k w := by
      have hlim : Tendsto l (𝓝 t) (𝓝 (l t)) := hl.continuousAt
      filter_upwards [hlim.eventually (near_chart Z hP hp σ hs i (l t) ht)] with w hw
      unfold W
      rw [hΦ]
      exact congrArg Prod.snd (hw (k w)).2
    constructor
    · intro hh t
      let i := Z.indexAt (p (l t))
      have ht : (p ∘ l) t ∈ Z.baseSet i := Z.mem_baseSet_at _
      have hn := label i t ht
      filter_upwards [hn, hh.2 i t ht] with w hw hw'
      exact mul_left_cancel (hw.symm.trans (hw'.trans hn.self_of_nhds))
    · intro hh
      refine ⟨hb, ?_⟩
      intro i t ht
      have hn := label i t ht
      filter_upwards [hn, hh t] with w hw hw'
      exact hw.trans ((congrArg (fun g : G => (Z.localTriv i (σ (l t))).2 * g) hw').trans
        hn.self_of_nhds.symm)

end Comparison

/-- Horizontal trivialization and deck descent for the principal bundle
in the monodromy step of Lemma 3.23.

The surface has its complex one-dimensional atlas. Genus is specified
by the convention b₁ = 2g. The connected structure group is presented
by a faithful closed reductive matrix realization with its matrix topology.
An onto covering with simply connected total space is a universal cover,
and D specifies its left identification with the group of deck maps.
The two atlas conditions on Z are the flat principal transition laws. -/
theorem horizontalDeckDescent
    (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ, ℂ) ⊤ S] (g : ℕ)
    (G : Type) [Group G] [τ : TopologicalSpace G] [IsTopologicalGroup G]
    [ConnectedSpace G]
    (_reductive : ∃ (R : ReductiveGroup) (j : G ≃* R.Points),
      τ = TopologicalSpace.induced (fun a : G => R.coord (j a)) inferInstance)
    {ι : Type} (Z : FiberBundleCore ι S G) (flat : Flat Z)
    (principal : PrincipalChanges Z) (s : S)
    (_genus : Module.finrank ℂ ↥(periodSpace (FundamentalGroup S s)) = 2 * g)
    (E : Type) [TopologicalSpace E] [SimplyConnectedSpace E]
    (p : E → S) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (x₀ : E) (hx₀ : p x₀ = s) (D : FundamentalGroup S s ≃* deckGroup p)
    (u : {v : Z.TotalSpace // Z.proj v = s}) :
    ∃ (σ : E → Z.TotalSpace) (ρ : FundamentalGroup S s →* G)
      (Φ : Quotient (diagonal D ρ) ≃ₜ Z.TotalSpace),
      σ x₀ = u.val ∧ Continuous σ ∧ HorizontalSection Z p σ ∧
      (∀ γ x, actRight Z (σ (deckEval D γ x)) (ρ γ) = σ x) ∧
      (∀ x h, Φ (orbitPoint D ρ x h) = actRight Z (σ x) h) ∧
      FlatPrincipalIso Z D ρ Φ := by
  let : LocallyPathConnectedSpace E := coverLocallyPathConnected cover
  obtain ⟨σ, h₀, hs⟩ := horizontalLift Z flat cover x₀ u.val (u.property.trans hx₀.symm)
  obtain ⟨ρ, hρ⟩ := representation Z principal cover D σ hs x₀
  obtain ⟨Φ, hΦ, hflat⟩ := comparison Z principal cover onto D σ hs ρ hρ
  refine ⟨σ, ρ, Φ, h₀, ?_, hs, hρ, hΦ, hflat⟩
  have hq : Continuous (Quotient.mk (diagonal D ρ)) := by
    rw [continuous_def]
    intro V hV
    exact hV
  have h1 : Continuous (fun x : E => (x, (1 : G))) := continuous_id.prodMk continuous_const
  have he : σ = fun x => Φ (orbitPoint D ρ x 1) := by
    funext x
    rw [hΦ, right_one]
  rw [he]
  exact Φ.continuous.comp (hq.comp h1)

end NzLean.HolomorphicConnections.FlatPrincipalDeckDescent

end
