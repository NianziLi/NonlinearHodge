import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicEffectiveActionQuotient

/-!
Li–Sheng, arXiv 2602.13838v3, §3.1, proof of Corollary 3.8,
source line 1246. This is the identification of the associated
fibrations used when passing to the effective group.

We use the atlas description of a holomorphic bundle. The total space
of a family P is its dependent sum. Principal coordinates are
fiberwise equivariant bijections on an open cover, with holomorphic
transition functions. Coordinates can be extended set theoretically
outside their opens, as in Principal.ofLocal. Regularity and splitting
conditions are imposed on the chart domains.

Both orbit spaces below are quotients by the indicated actions. The
tangent and splitting calculations use complex Fréchet derivatives of
product chart expressions, including changes of base and fiber charts.
Vertical fibers are also realized as submodules of compatible families
of chart vectors.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace NzLean.HolomorphicConnections

open OrbitTest CosetChart QuotientCharts

namespace EffectiveAssociatedChartTransport

section Analytic

variable (B E : Type*)
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S G : Type*} [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace G] [ChartedSpace E G]

/-- Holomorphy at a point in the centered charts of the quotient theorem. -/
def ChartHolAt (g : S → G) (s : S) : Prop :=
  ContinuousAt g s ∧ DifferentiableAt ℂ (localMap B E g s) 0

/-- Joint holomorphy of the fiber component over a base point. -/
def JointHolAt (k : S → G → G) (s : S) : Prop :=
  ∀ y : G, ContinuousAt (fun p : S × G => k p.1 p.2) (s,y) ∧
    DifferentiableAt ℂ (jointCoords B E E k s y) (0,0)

variable {B E}

private theorem postHol {A H : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace H] [ChartedSpace A H]
    {g : S → G} {q : G → H} {s : S}
    (hg : ChartHolAt B E g s) (hq : ChartDiff E A q) :
    ChartHolAt B A (fun t => q (g t)) s := by
  have ht : Tendsto g (𝓝 s) (𝓝 (g s)) := hg.1
  refine ⟨(hq.1.tendsto (g s)).comp ht, ?_⟩
  have hd : DifferentiableAt ℂ (localMap E A q (g s))
      (localMap B E g s 0) := by
    rw [localMap_zero]
    exact hq.2 (g s)
  have hu : ∀ᶠ v in 𝓝 (0 : B),
      g (uncoord B s v) ∈ (chartAt E (g s)).source :=
    (ht.comp (uncoord_tendsto B s))
      ((chartAt E (g s)).open_source.mem_nhds (mem_chart_source E (g s)))
  refine (hd.comp (0 : B) hg.2).congr_of_eventuallyEq ?_
  refine hu.mono ?_
  intro v hv
  simp only [Function.comp_apply, localMap, uncoord_coord E (g s) hv]

private theorem actHol {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y]
    {g : S → G} {a : G → Y → Y} {s : S}
    (hg : ChartHolAt B E g s) (ha : HolomorphicPair E V V a) :
    JointHolAt B V (fun t y => a (g t) y) s := by
  intro y
  have ht : Tendsto g (𝓝 s) (𝓝 (g s)) := hg.1
  constructor
  · have h₁ : Tendsto (fun p : S × Y => g p.1) (𝓝 (s,y)) (𝓝 (g s)) :=
      ht.comp (continuous_fst.tendsto (s,y))
    have h₂ : Tendsto (Prod.snd : S × Y → Y) (𝓝 (s,y)) (𝓝 y) :=
      continuous_snd.tendsto (s,y)
    exact (ha.1.tendsto (g s,y)).comp (h₁.prodMk_nhds h₂)
  · let k : B × V → E × V := fun p => (localMap B E g s p.1,p.2)
    have hf : DifferentiableAt ℂ (Prod.fst : B × V → B) (0,0) :=
      differentiableAt_fst
    have h₁ : DifferentiableAt ℂ (fun p : B × V => localMap B E g s p.1)
        (0,0) := by
      have hc := hg.2.comp ((0 : B),(0 : V)) hf
      exact hc
    have hk : DifferentiableAt ℂ k (0,0) :=
      h₁.prodMk differentiableAt_snd
    have hz : k (0,0) = (0,0) := Prod.ext (localMap_zero B E g s) rfl
    obtain ⟨W,ho,hw,hd⟩ := ha.2 (g s) y
    have da : DifferentiableAt ℂ (jointCoords E V V a (g s) y) (k (0,0)) := by
      rw [hz]
      exact hd.differentiableAt (ho.mem_nhds hw)
    have hu : ∀ᶠ p in 𝓝 ((0 : B),(0 : V)),
        g (uncoord B s p.1) ∈ (chartAt E (g s)).source :=
      ((ht.comp (uncoord_tendsto B s)).comp
        (continuous_fst.tendsto ((0 : B),(0 : V))))
          ((chartAt E (g s)).open_source.mem_nhds (mem_chart_source E (g s)))
    refine (da.comp (0,0) hk).congr_of_eventuallyEq ?_
    refine hu.mono ?_
    intro p hp
    simp only [k, Function.comp_apply, jointCoords, localMap,
      uncoord_coord E (g s) hp]

private theorem sndHol (s : S) :
    JointHolAt B E (fun (_ : S) (y : G) => y) s := by
  intro y
  refine ⟨continuous_snd.continuousAt, ?_⟩
  have hd : DifferentiableAt ℂ (Prod.snd : B × E → E) (0,0) :=
    differentiableAt_snd
  have ht : Tendsto (Prod.snd : B × E → E)
      (𝓝 ((0 : B),(0 : E))) (𝓝 (0 : E)) := continuous_snd.tendsto _
  refine hd.congr_of_eventuallyEq ?_
  exact ht (coord_uncoord E y)

end Analytic

structure Cover (ι S : Type*) [TopologicalSpace S] where
  domain : ι → Set S
  isOpen : ∀ i, IsOpen (domain i)
  covers : ∀ s, ∃ i, s ∈ domain i

def Cover.pick {ι S : Type*} [TopologicalSpace S]
    (U : Cover ι S) (s : S) : ι := Classical.choose (U.covers s)

abbrev Frames (ι : Type*) {S : Type*} (X : S → Type*) (Y : Type*) :=
  ι → (s : S) → X s ≃ Y

/-- Change from frame j to frame i. -/
def overlap {ι S Y : Type*} {X : S → Type*}
    (c : Frames ι X Y) (i j : ι) (s : S) (y : Y) : Y :=
  c i s ((c j s).symm y)

/-- Principal bundle data in local right-equivariant frames. -/
structure Principal {ι S : Type*} [TopologicalSpace S]
    (U : Cover ι S) (G : Type*) [Group G] (P : S → Type*) where
  r : (s : S) → P s → G → P s
  c : Frames ι P G
  equivariant : ∀ i s p g, c i s (r s p g) = c i s p * g

namespace Principal

variable {ι S G H : Type*} [TopologicalSpace S] [Group G] [Group H]
  {U : Cover ι S} {P : S → Type*}

/-- A local family of principal frames supplies total coordinate
functions by choosing a frame containing the point outside each open. -/
def ofLocal (r : (s : S) → P s → G → P s)
    (f : (i : ι) → (s : S) → s ∈ U.domain i → P s ≃ G)
    (h : ∀ i s hi p g, f i s hi (r s p g) = f i s hi p * g) :
    Principal U G P := by
  classical
  let j : (i : ι) → (s : S) → {k : ι // s ∈ U.domain k} :=
    fun i s => if hi : s ∈ U.domain i then ⟨i,hi⟩
      else ⟨U.pick s,Classical.choose_spec (U.covers s)⟩
  exact ⟨r, fun i s => f (j i s).1 s (j i s).2,
    fun i s p g => h (j i s).1 s (j i s).2 p g⟩

variable (D : Principal U G P)

theorem right_one (s : S) (p : P s) : D.r s p 1 = p := by
  apply (D.c (U.pick s) s).injective
  rw [D.equivariant, mul_one]

theorem right_mul (s : S) (p : P s) (a b : G) :
    D.r s (D.r s p a) b = D.r s p (a*b) := by
  apply (D.c (U.pick s) s).injective
  rw [D.equivariant, D.equivariant, D.equivariant, mul_assoc]

theorem uniqueTranslate (s : S) (p t : P s) :
    ∃! g : G, D.r s p g = t := by
  let i := U.pick s
  refine ⟨(D.c i s p)⁻¹ * D.c i s t, ?_, ?_⟩
  · apply (D.c i s).injective
    rw [D.equivariant, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro g hg
    have h := D.equivariant i s p g
    rw [hg] at h
    rw [h, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The local section is the inverse image of 1 in its frame. -/
def transFn (i j : ι) (s : S) : G :=
  D.c i s ((D.c j s).symm 1)

theorem changePoint (i j : ι) (s : S) (p : P s) :
    D.c i s p = D.transFn i j s * D.c j s p := by
  have h : D.r s ((D.c j s).symm 1) (D.c j s p) = p := by
    apply (D.c j s).injective
    rw [D.equivariant, Equiv.apply_symm_apply, one_mul]
  exact (congrArg (D.c i s) h.symm).trans (D.equivariant i s _ _)

theorem changes (i j : ι) (s : S) (g : G) :
    overlap D.c i j s g = D.transFn i j s * g := by
  unfold overlap
  exact (D.changePoint i j s ((D.c j s).symm g)).trans
    (congrArg (fun a => D.transFn i j s * a) ((D.c j s).apply_symm_apply g))

theorem diagonal (i : ι) (s : S) : D.transFn i i s = 1 :=
  (D.c i s).apply_symm_apply 1

theorem cocycle (i j k : ι) (s : S) :
    D.transFn i k s = D.transFn i j s * D.transFn j k s :=
  D.changePoint i j s ((D.c k s).symm 1)

/-- Orbit relation for the right action of the kernel of q. -/
def modRel (q : G →* H) (s : S) : Setoid (P s) where
  r p t := ∃ g : G, q g = 1 ∧ D.r s p g = t
  iseqv := by
    constructor
    · intro p
      exact ⟨1,map_one q,D.right_one s p⟩
    · intro p t h
      obtain ⟨g,hg,hp⟩ := h
      refine ⟨g⁻¹,?_,?_⟩
      · rw [map_inv, hg, inv_one]
      · rw [← hp, D.right_mul, mul_inv_cancel, D.right_one]
    · intro p t z h k
      obtain ⟨a,ha,hp⟩ := h
      obtain ⟨b,hb,ht⟩ := k
      refine ⟨a*b,?_,?_⟩
      · rw [map_mul, ha, hb, one_mul]
      · rw [← D.right_mul, hp, ht]

abbrev Reduced (q : G →* H) (s : S) := Quotient (D.modRel q s)

def cls (q : G →* H) (s : S) (p : P s) : D.Reduced q s :=
  Quotient.mk (D.modRel q s) p

theorem cls_eq (q : G →* H) (s : S) (p t : P s) :
    D.cls q s p = D.cls q s t ↔ ∃ g : G, q g = 1 ∧ D.r s p g = t := by
  change Quotient.mk (D.modRel q s) p = Quotient.mk (D.modRel q s) t ↔
    (D.modRel q s).r p t
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def readClass (q : G →* H) (i : ι) (s : S) : D.Reduced q s → H :=
  Quotient.lift (fun p : P s => q (D.c i s p)) (by
    intro p t h
    change ∃ g : G, q g = 1 ∧ D.r s p g = t at h
    obtain ⟨g,hg,hp⟩ := h
    rw [← hp, D.equivariant, map_mul, hg, mul_one])

/-- Descending a frame gives a bijection from the orbit fiber to H. -/
def reducedChart (q : G →* H) (onto : Function.Surjective q)
    (i : ι) (s : S) : D.Reduced q s ≃ H :=
  Equiv.ofBijective (D.readClass q i s) (by
    constructor
    · intro x z
      refine Quotient.inductionOn x ?_
      intro p
      refine Quotient.inductionOn z ?_
      intro t h
      change q (D.c i s p) = q (D.c i s t) at h
      apply Quotient.sound
      change ∃ g : G, q g = 1 ∧ D.r s p g = t
      refine ⟨(D.c i s p)⁻¹ * D.c i s t,?_,?_⟩
      · rw [map_mul, map_inv, h, inv_mul_cancel]
      · apply (D.c i s).injective
        rw [D.equivariant, ← mul_assoc, mul_inv_cancel, one_mul]
    · intro z
      obtain ⟨g,hg⟩ := onto z
      refine ⟨D.cls q s ((D.c i s).symm g),?_⟩
      change q (D.c i s ((D.c i s).symm g)) = z
      rw [Equiv.apply_symm_apply, hg])

theorem reducedChart_cls (q : G →* H) (onto : Function.Surjective q)
    (i : ι) (s : S) (p : P s) :
    D.reducedChart q onto i s (D.cls q s p) = q (D.c i s p) := rfl

/-- The representative formula proves independence of the frame used
to define the descended right action. -/
def reducedRight (q : G →* H) (onto : Function.Surjective q)
    (s : S) (x : D.Reduced q s) (h : H) : D.Reduced q s :=
  (D.reducedChart q onto (U.pick s) s).symm
    (D.reducedChart q onto (U.pick s) s x * h)

theorem reducedRight_cls (q : G →* H) (onto : Function.Surjective q)
    (s : S) (p : P s) (g : G) :
    D.reducedRight q onto s (D.cls q s p) (q g) =
      D.cls q s (D.r s p g) := by
  apply (D.reducedChart q onto (U.pick s) s).injective
  unfold reducedRight
  rw [Equiv.apply_symm_apply, D.reducedChart_cls, D.reducedChart_cls,
    D.equivariant, map_mul]

def quotientAtlas (q : G →* H) (onto : Function.Surjective q) :
    Principal U H (D.Reduced q) where
  r := D.reducedRight q onto
  c := D.reducedChart q onto
  equivariant := by
    intro i s x h
    obtain ⟨g,hg⟩ := onto h
    rw [← hg]
    refine Quotient.inductionOn x ?_
    intro p
    change D.reducedChart q onto i s
      (D.reducedRight q onto s (D.cls q s p) (q g)) =
        D.reducedChart q onto i s (D.cls q s p) * q g
    rw [D.reducedRight_cls, D.reducedChart_cls, D.reducedChart_cls,
      D.equivariant, map_mul]

/-- The balanced relation implements [p g,y] = [p,g • y]. -/
def balanced (Y : Type*) [MulAction G Y] (s : S) : Setoid (P s × Y) where
  r u v := ∃ g : G, D.r s u.1 g = v.1 ∧ u.2 = g • v.2
  iseqv := by
    constructor
    · intro u
      exact ⟨1,D.right_one s u.1,(one_smul G u.2).symm⟩
    · intro u v h
      obtain ⟨g,hp,hy⟩ := h
      refine ⟨g⁻¹,?_,?_⟩
      · rw [← hp, D.right_mul, mul_inv_cancel, D.right_one]
      · rw [hy, ← mul_smul, inv_mul_cancel, one_smul]
    · intro u v w h k
      obtain ⟨a,hp,hy⟩ := h
      obtain ⟨b,ht,hz⟩ := k
      refine ⟨a*b,?_,?_⟩
      · rw [← D.right_mul, hp, ht]
      · rw [hy, hz, mul_smul]

abbrev Associated (Y : Type*) [MulAction G Y] (s : S) :=
  Quotient (D.balanced Y s)

def pair (Y : Type*) [MulAction G Y] (s : S) (p : P s) (y : Y) :
    D.Associated Y s := Quotient.mk (D.balanced Y s) (p,y)

def readPair (Y : Type*) [MulAction G Y] (i : ι) (s : S) :
    D.Associated Y s → Y :=
  Quotient.lift (fun u : P s × Y => D.c i s u.1 • u.2) (by
    intro u v h
    change ∃ g : G, D.r s u.1 g = v.1 ∧ u.2 = g • v.2 at h
    obtain ⟨g,hp,hy⟩ := h
    rw [hy, ← hp, D.equivariant, mul_smul])

/-- Product coordinates on the associated fibration. -/
def aChart (Y : Type*) [MulAction G Y] (i : ι) (s : S) :
    D.Associated Y s ≃ Y where
  toFun := D.readPair Y i s
  invFun y := D.pair Y s ((D.c i s).symm 1) y
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨p,y⟩
    change Quotient.mk (D.balanced Y s)
      ((D.c i s).symm 1,D.c i s p • y) = Quotient.mk (D.balanced Y s) (p,y)
    apply Quotient.sound
    change ∃ g : G, D.r s ((D.c i s).symm 1) g = p ∧ D.c i s p • y = g • y
    refine ⟨D.c i s p,?_,rfl⟩
    apply (D.c i s).injective
    rw [D.equivariant, Equiv.apply_symm_apply, one_mul]
  right_inv := by
    intro y
    change D.c i s ((D.c i s).symm 1) • y = y
    rw [Equiv.apply_symm_apply, one_smul]

theorem aChart_pair (Y : Type*) [MulAction G Y]
    (i : ι) (s : S) (p : P s) (y : Y) :
    D.aChart Y i s (D.pair Y s p y) = D.c i s p • y := rfl

theorem associatedChange (Y : Type*) [MulAction G Y]
    (i j : ι) (s : S) (y : Y) :
    overlap (D.aChart Y) i j s y = D.transFn i j s • y := rfl

end Principal

section Regularity

variable (B E : Type*)
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι S G : Type*} [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace G] [ChartedSpace E G]

/-- A holomorphic product atlas has jointly holomorphic changes on
all overlaps, with the base coordinate unchanged. -/
def HolFrames {X : S → Type*} (U : Cover ι S) (c : Frames ι X G) : Prop :=
  ∀ i j s, s ∈ U.domain i → s ∈ U.domain j →
    JointHolAt B E (overlap c i j) s

variable [Group G] {U : Cover ι S} {P : S → Type*}

def HolPrincipal (D : Principal U G P) : Prop :=
  ∀ i j s, s ∈ U.domain i → s ∈ U.domain j →
    ChartHolAt B E (D.transFn i j) s

variable {B E}

private theorem principalHol {D : Principal U G P}
    (h : HolPrincipal B E D)
    (hm : HolomorphicPair E E E (fun a b : G => a*b)) :
    HolFrames B E U D.c := by
  intro i j s hi hj
  have he : overlap D.c i j = fun t g => D.transFn i j t * g :=
    funext fun t => funext fun g => D.changes i j t g
  rw [he]
  exact actHol (h i j s hi hj) hm

private theorem associatedHol {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y]
    {D : Principal U G P} (h : HolPrincipal B E D)
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    HolFrames B V U (D.aChart Y) := by
  intro i j s hi hj
  have he : overlap (D.aChart Y) i j = fun t y => D.transFn i j t • y :=
    funext fun t => funext fun y => D.associatedChange Y i j t y
  rw [he]
  exact actHol (h i j s hi hj) ha

end Regularity

section TotalSpaces

variable {ι S Y : Type*} {X Z : S → Type*}

def totalEquiv (e : (s : S) → X s ≃ Z s) : (Σ s, X s) ≃ (Σ s, Z s) where
  toFun p := ⟨p.1,e p.1 p.2⟩
  invFun p := ⟨p.1,(e p.1).symm p.2⟩
  left_inv := by
    rintro ⟨s,x⟩
    exact congrArg (fun z : X s => (⟨s,z⟩ : Σ t, X t)) ((e s).symm_apply_apply x)
  right_inv := by
    rintro ⟨s,x⟩
    exact congrArg (fun z : Z s => (⟨s,z⟩ : Σ t, Z t)) ((e s).apply_symm_apply x)

def inside (c : Frames ι X Y) (d : Frames ι Z Y)
    (e : (s : S) → X s ≃ Z s) (i : ι) (s : S) (y : Y) : Y :=
  d i s (e s ((c i s).symm y))

variable [TopologicalSpace S]

/-- The fiberwise frames give trivializations over the open sets. -/
def productChart (U : Cover ι S) (c : Frames ι X Y) (i : ι) :
    (Σ s : ↥(U.domain i), X s.1) ≃ (↥(U.domain i) × Y) where
  toFun p := (p.1,c i p.1.1 p.2)
  invFun p := ⟨p.1,(c i p.1.1).symm p.2⟩
  left_inv := by
    rintro ⟨s,x⟩
    exact congrArg (fun z : X s.1 => (⟨s,z⟩ : Σ t : ↥(U.domain i), X t.1))
      ((c i s.1).symm_apply_apply x)
  right_inv := by
    rintro ⟨s,y⟩
    exact congrArg (fun z : Y => (s,z)) ((c i s.1).apply_symm_apply y)

def fromProducts (U : Cover ι S) (c : Frames ι X Y)
    (u : Σ i : ι, ↥(U.domain i) × Y) : Σ s, X s :=
  ⟨u.2.1.1,(c u.1 u.2.1.1).symm u.2.2⟩

variable [TopologicalSpace Y]

/-- The topology obtained by gluing the product charts. -/
abbrev chartTopology (U : Cover ι S) (c : Frames ι X Y) :
    TopologicalSpace (Σ s, X s) :=
  TopologicalSpace.coinduced (fromProducts U c) inferInstance

def BundleContinuous (U : Cover ι S) (c : Frames ι X Y) (d : Frames ι Z Y)
    (e : (s : S) → X s ≃ Z s) : Prop :=
  letI : TopologicalSpace (Σ s, X s) := chartTopology U c
  letI : TopologicalSpace (Σ s, Z s) := chartTopology U d
  Continuous (totalEquiv e)

private theorem continuousOver (U : Cover ι S)
    (c : Frames ι X Y) (d : Frames ι Z Y) (e : (s : S) → X s ≃ Z s)
    (he : ∀ i s x, d i s (e s x) = c i s x) :
    BundleContinuous U c d e := by
  have square : (totalEquiv e) ∘ fromProducts U c = fromProducts U d := by
    funext u
    rcases u with ⟨i,t,y⟩
    have h : e t.1 ((c i t.1).symm y) = (d i t.1).symm y := by
      apply (d i t.1).injective
      rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg (fun z : Z t.1 => (⟨t.1,z⟩ : Σ s, Z s)) h
  letI : TopologicalSpace (Σ s, X s) := chartTopology U c
  letI : TopologicalSpace (Σ s, Z s) := chartTopology U d
  change Continuous (totalEquiv e)
  rw [continuous_def]
  intro W hW
  change IsOpen (((totalEquiv e) ∘ fromProducts U c) ⁻¹' W)
  rw [square]
  exact hW

end TotalSpaces

/-- A local horizontal lift is a complex-linear map of the base
tangent space into the product tangent space, varying in the chart. -/
abbrev LiftData (B V ι S Y : Type*)
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  ι → S → Y → B × V → (B →L[ℂ] (B × V))

section TangentCharts

variable (B V : Type*)
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ι S Y : Type*} [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]

/-- The product chart uses bundle frame i and manifold charts at a,b. -/
def InBox (U : Cover ι S) (i : ι) (a : S) (b : Y) (s : S) (y : Y) : Prop :=
  s ∈ U.domain i ∧ s ∈ (chartAt B a).source ∧ y ∈ (chartAt V b).source

def position (a : S) (b : Y) (s : S) (y : Y) : B × V :=
  ((chartAt B a) s,(chartAt V b) y)

def baseChange (a a' : S) (u : B) : B :=
  (chartAt B a') ((chartAt B a).symm u)

/-- Expression of an over-base map in arbitrary product coordinates. -/
def localForm (k : S → Y → Y) (a : S) (b : Y) (a' : S) (b' : Y)
    (p : B × V) : B × V :=
  (baseChange B a a' p.1,
   (chartAt V b') (k ((chartAt B a).symm p.1) ((chartAt V b).symm p.2)))

def dProjection (p : B × V) : (B × V) →L[ℂ] B :=
  fderiv ℂ (Prod.fst : B × V → B) p

abbrev Vertical (p : B × V) :=
  ↥(LinearMap.ker (dProjection B V p).toLinearMap)

/-- A vertical tangent vector at a point with fiber coordinates y i
is a compatible family of vectors in the kernels of the projection
differentials. Zero extension removes unused coordinates outside
the chart domains. -/
def verticalFiber (U : Cover ι S) (t : ι → ι → S → Y → Y)
    (s : S) (y : ι → Y) : Submodule ℂ (ι → S → Y → B × V) where
  carrier := {w |
    (∀ i a b, ¬ InBox B V U i a b s (y i) → w i a b = 0) ∧
    (∀ i a b, InBox B V U i a b s (y i) →
      dProjection B V (position B V a b s (y i)) (w i a b) = 0) ∧
    ∀ i j a b a' b', InBox B V U i a b s (y i) →
      InBox B V U j a' b' s (y j) →
      fderiv ℂ (localForm B V (t j i) a b a' b')
        (position B V a b s (y i)) (w i a b) = w j a' b'}
  zero_mem' := by
    refine ⟨?_,?_,?_⟩
    · intro i a b _
      rfl
    · intro i a b _
      exact map_zero (dProjection B V (position B V a b s (y i)))
    · intro i j a b a' b' _ _
      exact map_zero (fderiv ℂ (localForm B V (t j i) a b a' b')
        (position B V a b s (y i)))
  add_mem' := by
    intro w z hw hz
    refine ⟨?_,?_,?_⟩
    · intro i a b h
      change w i a b + z i a b = 0
      rw [hw.1 i a b h, hz.1 i a b h, add_zero]
    · intro i a b h
      change dProjection B V (position B V a b s (y i))
        (w i a b + z i a b) = 0
      rw [map_add, hw.2.1 i a b h, hz.2.1 i a b h, add_zero]
    · intro i j a b a' b' hi hj
      change fderiv ℂ (localForm B V (t j i) a b a' b')
        (position B V a b s (y i)) (w i a b + z i a b) =
          w j a' b' + z j a' b'
      rw [map_add, hw.2.2 i j a b a' b' hi hj, hz.2.2 i j a b a' b' hi hj]
  smul_mem' := by
    intro r w hw
    refine ⟨?_,?_,?_⟩
    · intro i a b h
      change r • w i a b = 0
      rw [hw.1 i a b h, smul_zero]
    · intro i a b h
      change dProjection B V (position B V a b s (y i)) (r • w i a b) = 0
      rw [map_smul, hw.2.1 i a b h, smul_zero]
    · intro i j a b a' b' hi hj
      change fderiv ℂ (localForm B V (t j i) a b a' b')
        (position B V a b s (y i)) (r • w i a b) = r • w j a' b'
      rw [map_smul, hw.2.2 i j a b a' b' hi hj]

/-- The linear equivalence on compatible families is induced in every
chart by the derivative of the given fiber map. -/
def VerticalTransport (U : Cover ι S) (s : S) (y : ι → Y)
    (k : ι → S → Y → Y)
    (M N : Submodule ℂ (ι → S → Y → B × V)) : Prop :=
  M = N ∧
    ∃ T : ↥M ≃ₗ[ℂ] ↥N, ∀ (w : ↥M) i a b,
      InBox B V U i a b s (y i) →
      (T w).val i a b = fderiv ℂ (localForm B V (k i) a b a b)
        (position B V a b s (y i)) (w.val i a b)

/-- Holomorphic splittings in atlas coordinates. The first condition
is holomorphy and the right inverse equation. The second is the full
change-of-frame equation for a map from the pulled-back base tangent
bundle to the total tangent bundle. -/
def HolLift (U : Cover ι S) (t : ι → ι → S → Y → Y)
    (L : LiftData B V ι S Y) : Prop :=
  (∀ i a b s y, InBox B V U i a b s y →
    let p := position B V a b s y
    DifferentiableAt ℂ (L i a b) p ∧
      ∀ v : B, dProjection B V p (L i a b p v) = v) ∧
  (∀ i j a b a' b' s y, InBox B V U i a b s y →
    InBox B V U j a' b' s (t j i s y) →
    let p := position B V a b s y
    let z := position B V a' b' s (t j i s y)
    ∀ v : B, fderiv ℂ (localForm B V (t j i) a b a' b') p (L i a b p v) =
      L j a' b' z (fderiv ℂ (baseChange B a a') p.1 v))

private theorem identityDerivative (a : S) (b : Y) (s : S) (y : Y)
    (hs : s ∈ (chartAt B a).source) (hy : y ∈ (chartAt V b).source) :
    HasFDerivAt (localForm B V (fun (_ : S) (z : Y) => z) a b a b)
      (ContinuousLinearMap.id ℂ (B × V)) (position B V a b s y) := by
  have h₁ : ∀ᶠ p in 𝓝 (position B V a b s y),
      p.1 ∈ (chartAt B a).target :=
    (continuous_fst.tendsto (position B V a b s y))
      ((chartAt B a).open_target.mem_nhds ((chartAt B a).map_source hs))
  have h₂ : ∀ᶠ p in 𝓝 (position B V a b s y),
      p.2 ∈ (chartAt V b).target :=
    (continuous_snd.tendsto (position B V a b s y))
      ((chartAt V b).open_target.mem_nhds ((chartAt V b).map_source hy))
  refine (hasFDerivAt_id (𝕜 := ℂ) (position B V a b s y)).congr_of_eventuallyEq ?_
  refine (h₁.and h₂).mono ?_
  intro p hp
  exact Prod.ext ((chartAt B a).right_inv hp.1) ((chartAt V b).right_inv hp.2)

variable {X Z : S → Type*}

/-- Identification in one direction. The differentiated changes agree
on overlaps. The induced maps on vertical kernels glue to the given
linear equivalences of vertical fibers. The final equation computes the
transported lift on every input vector. -/
def Transports (U : Cover ι S) (c : Frames ι X Y) (d : Frames ι Z Y)
    (e : (s : S) → X s ≃ Z s) : Prop :=
  (∀ z : (Σ s, X s), (totalEquiv e z).1 = z.1) ∧
  BundleContinuous U c d e ∧
  (∀ i s y, inside c d e i s y = y) ∧
  (∀ i s, s ∈ U.domain i → JointHolAt B V (inside c d e i) s) ∧
  (∀ i j a b a' b' p,
    fderiv ℂ (localForm B V (overlap c i j) a b a' b') p =
      fderiv ℂ (localForm B V (overlap d i j) a b a' b') p) ∧
  (∀ i a b s y, InBox B V U i a b s y →
    let p := position B V a b s y
    let f := localForm B V (inside c d e i) a b a b
    HasFDerivAt f (ContinuousLinearMap.id ℂ (B × V)) p ∧
      ∃ T : Vertical B V p ≃ₗ[ℂ] Vertical B V p,
        ∀ w : Vertical B V p, (T w).val = fderiv ℂ f p w.val) ∧
  (∀ s (x : X s),
    VerticalTransport B V U s (fun i => c i s x) (inside c d e)
      (verticalFiber B V U (overlap c) s (fun i => c i s x))
      (verticalFiber B V U (overlap d) s (fun i => d i s (e s x)))) ∧
  (∀ L : LiftData B V ι S Y, HolLift B V U (overlap c) L →
    HolLift B V U (overlap d) L ∧
      ∀ i a b s y, InBox B V U i a b s y → ∀ v : B,
        let p := position B V a b s y
        fderiv ℂ (localForm B V (inside c d e i) a b a b) p (L i a b p v) =
          L i a b p v)

private theorem transportOfFrames (U : Cover ι S)
    (c : Frames ι X Y) (d : Frames ι Z Y) (e : (s : S) → X s ≃ Z s)
    (he : ∀ i s x, d i s (e s x) = c i s x)
    (ht : overlap c = overlap d) : Transports B V U c d e := by
  have hi : ∀ i, inside c d e i = fun _ y => y := by
    intro i
    funext s y
    unfold inside
    rw [he, Equiv.apply_symm_apply]
  have hd : ∀ i a b s y, InBox B V U i a b s y →
      HasFDerivAt (localForm B V (inside c d e i) a b a b)
        (ContinuousLinearMap.id ℂ (B × V)) (position B V a b s y) := by
    intro i a b s y h
    rw [hi i]
    exact identityDerivative B V a b s y h.2.1 h.2.2
  refine ⟨fun _ => rfl, continuousOver U c d e he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s y
    exact congrFun (congrFun (hi i) s) y
  · intro i s _
    rw [hi i]
    exact sndHol s
  · intro i j a b a' b' p
    rw [ht]
  · intro i a b s y h
    have dh := hd i a b s y h
    refine ⟨dh, LinearEquiv.refl ℂ (Vertical B V (position B V a b s y)), ?_⟩
    intro w
    exact (congrArg (fun T : (B × V) →L[ℂ] (B × V) => T w.val) dh.fderiv).symm
  · intro s x
    have hx : (fun i => d i s (e s x)) = (fun i => c i s x) :=
      funext fun i => he i s x
    rw [ht, hx]
    refine ⟨rfl, LinearEquiv.refl ℂ _, ?_⟩
    intro w i a b h
    exact (congrArg (fun T : (B × V) →L[ℂ] (B × V) => T (w.val i a b))
      (hd i a b s (c i s x) h).fderiv).symm
  · intro L hL
    refine ⟨?_,?_⟩
    · rw [← ht]
      exact hL
    · intro i a b s y h v
      exact congrArg (fun T : (B × V) →L[ℂ] (B × V) =>
        T (L i a b (position B V a b s y) v)) (hd i a b s y h).fderiv

end TangentCharts

section Descent

variable (B A V : Type*)
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ι S G H : Type*} [TopologicalSpace S] [ChartedSpace B S]
  [Group G] [Group H] [TopologicalSpace H] [ChartedSpace A H]
  (Y : Type*) [TopologicalSpace Y] [ChartedSpace V Y]
  [MulAction G Y] [MulAction H Y]
  {U : Cover ι S} {P : S → Type*}

/-- Principal descent and both directions of the associated
biholomorphism, with their tangent and splitting formulas. -/
def Identification (D : Principal U G P) (q : G →* H) : Prop :=
  ∃ R : Principal U H (D.Reduced q),
    (∀ s p g, R.r s (D.cls q s p) (q g) = D.cls q s (D.r s p g)) ∧
    (∀ s (x z : D.Reduced q s), ∃! h : H, R.r s x h = z) ∧
    (∀ i s p, R.c i s (D.cls q s p) = q (D.c i s p)) ∧
    (∀ i s g, R.c i s (D.cls q s (D.r s ((D.c i s).symm 1) g)) = q g) ∧
    (∀ i j s, R.transFn i j s = q (D.transFn i j s)) ∧
    (∀ i j s h, overlap R.c i j s h = q (D.transFn i j s) * h) ∧
    (∀ i s, R.transFn i i s = 1) ∧
    (∀ i j k s, R.transFn i k s = R.transFn i j s * R.transFn j k s) ∧
    HolPrincipal B A R ∧ HolFrames B A U R.c ∧
    HolFrames B V U (D.aChart Y) ∧ HolFrames B V U (R.aChart Y) ∧
    overlap (D.aChart Y) = overlap (R.aChart Y) ∧
    ∃ e : ((s : S) → D.Associated Y s ≃ R.Associated Y s),
      (∀ s p y, e s (D.pair Y s p y) = R.pair Y s (D.cls q s p) y) ∧
      Transports B V U (D.aChart Y) (R.aChart Y) e ∧
      Transports B V U (R.aChart Y) (D.aChart Y) (fun s => (e s).symm)

variable {B A V Y}

private theorem identify {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G]
    (D : Principal U G P) (q : G →* H) (onto : Function.Surjective q)
    (hp : HolPrincipal B E D)
    (hy : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (hq : ChartDiff E A q)
    (hm : HolomorphicPair A A A (fun a b : H => a*b))
    (ha : ∀ (g : G) (y : Y), q g • y = g • y)
    (hy' : HolomorphicPair A V V (fun (h : H) (y : Y) => h • y)) :
    Identification B A V Y D q := by
  let R := D.quotientAtlas q onto
  have hc : ∀ i s p, R.c i s (D.cls q s p) = q (D.c i s p) :=
    fun i s p => D.reducedChart_cls q onto i s p
  have hf : ∀ i j s, R.transFn i j s = q (D.transFn i j s) := by
    intro i j s
    have h : (R.c j s).symm 1 = D.cls q s ((D.c j s).symm 1) := by
      apply (R.c j s).injective
      rw [Equiv.apply_symm_apply, hc, Equiv.apply_symm_apply, map_one]
    unfold Principal.transFn
    rw [h, hc]
  have hr : HolPrincipal B A R := by
    intro i j s hi hj
    have h : R.transFn i j = fun t => q (D.transFn i j t) := funext (hf i j)
    rw [h]
    exact postHol (hp i j s hi hj) hq
  have ho : overlap (D.aChart Y) = overlap (R.aChart Y) := by
    funext i j s y
    rw [D.associatedChange, R.associatedChange, hf, ha]
  -- Glue the chartwise identities. The representative computation
  -- proves independence of the frame chosen in the definition of e.
  let e : (s : S) → D.Associated Y s ≃ R.Associated Y s := fun s =>
    (D.aChart Y (U.pick s) s).trans (R.aChart Y (U.pick s) s).symm
  have hmk : ∀ s p y, e s (D.pair Y s p y) = R.pair Y s (D.cls q s p) y := by
    intro s p y
    apply (R.aChart Y (U.pick s) s).injective
    change R.aChart Y (U.pick s) s
      ((R.aChart Y (U.pick s) s).symm
        (D.aChart Y (U.pick s) s (D.pair Y s p y))) =
      R.aChart Y (U.pick s) s (R.pair Y s (D.cls q s p) y)
    rw [Equiv.apply_symm_apply, D.aChart_pair, R.aChart_pair, hc, ha]
  have he : ∀ i s x, R.aChart Y i s (e s x) = D.aChart Y i s x := by
    intro i s x
    refine Quotient.inductionOn x ?_
    rintro ⟨p,y⟩
    change R.aChart Y i s (e s (D.pair Y s p y)) =
      D.aChart Y i s (D.pair Y s p y)
    rw [hmk, R.aChart_pair, D.aChart_pair, hc, ha]
  have hei : ∀ i s z, D.aChart Y i s ((e s).symm z) = R.aChart Y i s z := by
    intro i s z
    have h := he i s ((e s).symm z)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  refine ⟨R, D.reducedRight_cls q onto, R.uniqueTranslate, hc, ?_, hf, ?_,
    R.diagonal, R.cocycle, hr, principalHol hr hm, associatedHol hp hy,
    associatedHol hr hy', ho, e, hmk,
    transportOfFrames B V U (D.aChart Y) (R.aChart Y) e he ho,
    transportOfFrames B V U (R.aChart Y) (D.aChart Y)
      (fun s => (e s).symm) hei ho.symm⟩
  · intro i s g
    rw [hc, D.equivariant, Equiv.apply_symm_apply, one_mul]
  · intro i j s h
    rw [R.changes, hf]

end Descent

/-- The effective quotient and canonical transport for an arbitrary
holomorphic principal bundle. The orbit equality explicitly identifies
the descended fibers with P/K for the ineffective subgroup K. -/
theorem canonicalTransport
    {B E V ι S G Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) 1 G]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    [MulAction G Y]
    [FiniteDimensional ℂ ↥(FiniteEvaluationsForVerticalFields.holFields V Y)]
    {U : Cover ι S} {P : S → Type*} (D : Principal U G P)
    (hP : HolPrincipal B E D)
    (hG : HolomorphicPair E E E (fun (a b : G) => a*b) ∧
      ChartDiff E E (fun a : G => a⁻¹))
    (hY : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    let N := ineffective G Y
    let r := Module.finrank ℂ E - Module.finrank ℂ ↥(commonKernel E V G Y 1)
    let A := Fin r → ℂ
    ∃ hn : N.Normal,
      letI : N.Normal := hn
      let H := G ⧸ N
      let q : G →* H := QuotientGroup.mk' N
      ∃ (C : ChartedSpace A H) (act : MulAction H Y),
        letI : ChartedSpace A H := C
        letI : MulAction H Y := act
        ∃ hM : IsManifold 𝓘(ℂ, A) 1 H,
          letI : IsManifold 𝓘(ℂ, A) 1 H := hM
          (HolomorphicPair A A A (fun (a b : H) => a*b) ∧
            ChartDiff A A (fun a : H => a⁻¹)) ∧
          ChartDiff E A q ∧ LocalSections E A q ∧
          (∀ (g : G) (y : Y), q g • y = g • y) ∧
          FaithfulSMul H Y ∧
          HolomorphicPair A V V (fun (h : H) (y : Y) => h • y) ∧
          (∀ (s : S) (p t : P s), D.cls q s p = D.cls q s t ↔
            ∃ g : G, g ∈ N ∧ D.r s p g = t) ∧
          Identification B A V Y D q := by
  let N := ineffective G Y
  let r := Module.finrank ℂ E - Module.finrank ℂ ↥(commonKernel E V G Y 1)
  let A := Fin r → ℂ
  obtain ⟨hn,rest⟩ :=
    HolomorphicEffectiveActionQuotient.existsUniqueEffectiveQuotient.{0} hG hY
  letI : N.Normal := hn
  let H := G ⧸ N
  let q : G →* H := QuotientGroup.mk' N
  obtain ⟨_,_,_,onto,_,_,_,C,act,hM,hh,hq,hloc,ha,hfaith,hy,_⟩ := rest
  letI : ChartedSpace A H := C
  letI : MulAction H Y := act
  letI : IsManifold 𝓘(ℂ, A) 1 H := hM
  have hker : ∀ g : G, q g = 1 ↔ g ∈ N := by
    intro g
    change (QuotientGroup.mk g : G ⧸ N) = 1 ↔ g ∈ N
    rw [QuotientGroup.eq_one_iff]
  have horbit : ∀ (s : S) (p t : P s), D.cls q s p = D.cls q s t ↔
      ∃ g : G, g ∈ N ∧ D.r s p g = t := by
    intro s p t
    rw [D.cls_eq]
    simp only [hker]
  exact ⟨hn,C,act,hM,hh,hq,hloc,ha,hfaith,hy,horbit,
    identify D q onto hP hY hq hh.1 ha hy⟩

end EffectiveAssociatedChartTransport

end NzLean.HolomorphicConnections

end
