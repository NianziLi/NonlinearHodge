import NonlinearBKNMorphism.Geometry.WeilCriterion.Representations.WeilCoveringHom
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Group.Quotient

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv:2602.13838v3,
Associated bundles, Definition 2.34, line 1051. This is the auxiliary
covering and descent step for the complexification description.

The based fundamental group map uses the covering model of
PaperGeometry.WeilCoveringHom. Its computation on based paths identifies
it with the map induced by the inclusion. The complex charts below are
constructed from open partial homeomorphisms to the ambient group.
-/

noncomputable section

open Set Filter Topology ContinuousMonoidHom
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil

namespace NzLean.Algebra.CentralQuotientCoverKernel

set_option maxHeartbeats 2700000

universe u v w r k

theorem normalOfCentral {P : Type u} [Group P] (Z : Subgroup P)
    (hc : ∀ z ∈ Z, ∀ g : P, g * z = z * g) : Z.Normal := by
  constructor
  intro z hz g
  rw [hc z hz g, mul_assoc, mul_inv_cancel, mul_one]
  exact hz

def inclusion {G : Type u} [Group G] [TopologicalSpace G]
    (L : Subgroup G) : L →ₜ* G where
  toFun := fun x => x.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  continuous_toFun := continuous_subtype_val

/-- Uniqueness of lifts on the product proves multiplicativity of the
specified identity-preserving continuous lift. -/
def basedLift {U S G : Type u}
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [SimplyConnectedSpace U]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [Group G] [TopologicalSpace G]
    (q : S →* G) (cq : IsCoveringMap q) (f : U →* G)
    (i : U → S) (ci : Continuous i) (i1 : i 1 = 1)
    (hi : ∀ x, q (i x) = f x) : U →ₜ* S where
  toFun := i
  map_one' := i1
  map_mul' := by
    have hl : Continuous (fun z : U × U => i (z.1 * z.2)) :=
      ci.comp (continuous_fst.mul continuous_snd)
    have hr : Continuous (fun z : U × U => i z.1 * i z.2) :=
      (ci.comp continuous_fst).mul (ci.comp continuous_snd)
    have he : q ∘ (fun z : U × U => i (z.1 * z.2)) =
        q ∘ (fun z : U × U => i z.1 * i z.2) := by
      funext z
      change q (i (z.1 * z.2)) = q (i z.1 * i z.2)
      rw [hi, map_mul, map_mul, hi, hi]
    have hm := cq.eq_of_comp_eq hl hr he (1, 1) (by simp [i1])
    exact fun a b => congrFun hm (a, b)
  continuous_toFun := ci

/-- Transport surjectivity through the two endpoint equivalences. Both
of the equivalences use the same inverse-displacement convention. -/
private theorem coverKernel {U G S B : Type u}
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [SimplyConnectedSpace U]
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [SimplyConnectedSpace S]
    [Group G] [TopologicalSpace G] [Group B] [TopologicalSpace B]
    (p : U →* G) (cp : IsCoveringMap p) (sp : Function.Surjective p)
    (q : S →* B) (cq : IsCoveringMap q) (sq : Function.Surjective q)
    (j : G →ₜ* B) (i : U →ₜ* S) (hi : ∀ t, q (i t) = j (p t))
    (hpi : Function.Surjective
      (fundamentalGroupHomOfCovers p cp sp q cq sq j i hi)) :
    q.ker = p.ker.map i.toMonoidHom := by
  apply SetLike.ext
  intro s
  change q s = 1 ↔ ∃ t : U, p t = 1 ∧ i t = s
  constructor
  · intro hs
    let ep := fundamentalGroupEquivCoverKernel p cp sp
    let eqv := fundamentalGroupEquivCoverKernel q cq sq
    let z : q.ker := ⟨s, hs⟩
    obtain ⟨γ, hγ⟩ := hpi (eqv.symm z)
    have he : coveringKernelHom p q j i hi (ep γ) = z := by
      apply eqv.symm.injective
      exact hγ
    exact ⟨(ep γ).val, (ep γ).property,
      congrArg (fun a : q.ker => a.val) he⟩
  · rintro ⟨t, ht, rfl⟩
    rw [hi, ht, map_one]

/-- Enlarge the covering kernel by the inverse image of D. -/
private theorem enlargeKernel {U S G Y : Type u}
    [Group U] [Group S] [Group G] [Group Y]
    (D L : Subgroup G) (hD : D ≤ L)
    (ρ : G →* Y) (hρ : ∀ x, ρ x = 1 ↔ x ∈ D)
    (q : S →* G) (p : U →* L) (i : U →* S)
    (sp : Function.Surjective p) (hi : ∀ t, q (i t) = L.subtype (p t))
    (hk : q.ker = p.ker.map i) :
    (ρ.comp q).ker = (D.comap (L.subtype.comp p)).map i := by
  apply SetLike.ext
  intro s
  change ρ (q s) = 1 ↔ ∃ t : U, L.subtype (p t) ∈ D ∧ i t = s
  rw [hρ]
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := sp ⟨q s, hD hs⟩
    have hqt : q (i t) = q s := (hi t).trans (congrArg L.subtype ht)
    have hdiff : s * (i t)⁻¹ ∈ q.ker := by
      change q (s * (i t)⁻¹) = 1
      rw [map_mul, map_inv, hqt, mul_inv_cancel]
    rw [hk] at hdiff
    obtain ⟨a, ha, he⟩ := hdiff
    change p a = 1 at ha
    refine ⟨a * t, ?_, ?_⟩
    · rw [map_mul p, ha, one_mul, ht]
      exact hs
    · rw [map_mul i, he, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨t, ht, rfl⟩
    rw [hi]
    exact ht

/-- An identity chart supplies a connected neighborhood of the identity.
Translations then give openness of the whole identity component. -/
private theorem componentOpen (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [ChartedSpace E P] (A : Subgroup P)
    (hA : (A : Set P) = connectedComponent (1 : P)) :
    IsOpen (A : Set P) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let e := chartAt E (1 : P)
  have hm : (1 : P) ∈ e.source := mem_chart_source E _
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp e.open_target (e 1) (e.map_source hm)
  have hc : IsPreconnected (e.symm '' Metric.ball (e 1) d) :=
    (convex_ball (e 1) d).isPreconnected.image e.symm (e.symm.continuousOn.mono hball)
  have hbase : (1 : P) ∈ e.symm '' Metric.ball (e 1) d :=
    ⟨e 1, Metric.mem_ball_self hd, e.left_inv hm⟩
  have hsub := hc.subset_connectedComponent hbase
  have hn : (A : Set P) ∈ 𝓝 (1 : P) := by
    rw [hA]
    have hv : ∀ᶠ t in 𝓝 (1 : P), e t ∈ Metric.ball (e 1) d :=
      (e.continuousAt hm) (Metric.ball_mem_nhds _ hd)
    filter_upwards [e.open_source.mem_nhds hm, hv] with t ht hte
    exact hsub ⟨e t, hte, e.left_inv ht⟩
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  have c : ContinuousAt (fun t : P => x⁻¹ * t) x :=
    continuousAt_const.mul continuousAt_id
  have hnx : (A : Set P) ∈ 𝓝 (x⁻¹ * x) := by
    rw [inv_mul_cancel]
    exact hn
  have hv : ∀ᶠ t in 𝓝 x, x⁻¹ * t ∈ A := c hnx
  filter_upwards [hv] with t ht
  change t ∈ A
  have hprod : x * (x⁻¹ * t) ∈ A := A.mul_mem hx ht
  rw [← mul_assoc, mul_inv_cancel, one_mul] at hprod
  exact hprod

private theorem openInclusion {X : Type u} [TopologicalSpace X]
    {s : Set X} (hs : IsOpen s) : IsOpenMap (Subtype.val : s → X) := by
  intro V hV
  change @IsOpen s (TopologicalSpace.induced (Subtype.val : s → X) inferInstance) V at hV
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
  have he : (Subtype.val : s → X) '' ((Subtype.val : s → X) ⁻¹' U) = U ∩ s := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.property⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx'⟩, hx, rfl⟩
  rw [he]
  exact hU.inter hs

/-- An open subgroup of a connected topological group is the whole group. -/
private theorem openOnto {X Y : Type u}
    [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [ConnectedSpace Y]
    (q : X →* Y) (ho : IsOpenMap q) : Function.Surjective q := by
  let R := q.range
  have hR : IsOpen (R : Set Y) := by
    change IsOpen (Set.range q)
    simpa only [Set.image_univ] using ho univ isOpen_univ
  have hRc : IsOpen (R : Set Y)ᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro y hy
    have c : ContinuousAt (fun t : Y => t⁻¹ * y) y :=
      continuousAt_id.inv.mul continuousAt_const
    have hm : y⁻¹ * y ∈ R := by
      rw [inv_mul_cancel]
      exact R.one_mem
    have hn : ∀ᶠ t in 𝓝 y, t⁻¹ * y ∈ R := c (hR.mem_nhds hm)
    filter_upwards [hn] with t ht
    intro ht'
    apply hy
    change y ∈ R
    have hprod : t * (t⁻¹ * y) ∈ R := R.mul_mem ht' ht
    rw [← mul_assoc, mul_inv_cancel, one_mul] at hprod
    exact hprod
  intro y
  change y ∈ R
  by_contra hy
  have bad := isPreconnected_univ (R : Set Y) (R : Set Y)ᶜ hR hRc (by simp)
    ⟨1, Set.mem_univ _, R.one_mem⟩ ⟨y, Set.mem_univ _, hy⟩
  simp at bad

private def HasInjNeighborhoods {X Y : Type u} [TopologicalSpace X]
    (f : X → Y) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Set.InjOn f U

/-- Removing the nonidentity elements of the finite kernel gives the
neighborhood in which distinct kernel translates cannot meet. -/
private theorem finiteKernelInj {P Y : Type u}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Y]
    (π : P →* Y) (hf : Set.Finite {x : P | π x = 1}) :
    HasInjNeighborhoods π := by
  let bad : Set P := {x | π x = 1 ∧ x ≠ 1}
  have hb : bad.Finite := hf.subset fun _ h => h.1
  have ho : IsOpen ((fun z : P × P => z.1 * z.2⁻¹) ⁻¹' badᶜ) :=
    hb.isClosed.isOpen_compl.preimage (continuous_fst.mul continuous_snd.inv)
  intro x
  have hx : (x, x) ∈ (fun z : P × P => z.1 * z.2⁻¹) ⁻¹' badᶜ := by
    change x * x⁻¹ ∉ bad
    rw [mul_inv_cancel]
    exact fun h => h.2 rfl
  have hn := ho.mem_nhds hx
  rw [nhds_prod_eq] at hn
  obtain ⟨V, hV, W, hW, hw⟩ := Filter.mem_prod_iff.mp hn
  obtain ⟨U, hu, huo, hxu⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  refine ⟨U, huo, hxu, ?_⟩
  intro a ha b hb' hab
  have hm : (a, b) ∈ V ×ˢ W := ⟨(hu ha).1, (hu hb').2⟩
  have hnot : a * b⁻¹ ∉ bad := hw hm
  by_contra hne
  apply hnot
  refine ⟨?_, fun he => hne (mul_inv_eq_one.mp he)⟩
  rw [map_mul, map_inv, hab, mul_inv_cancel]

private theorem coverInj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsCoveringMap f) : HasInjNeighborhoods f := by
  intro x
  obtain ⟨e, hx, he⟩ := hf.isLocalHomeomorph x
  have hag (t : X) : e t = f t := (congrFun he t).symm
  refine ⟨e.source, e.open_source, hx, ?_⟩
  intro a ha b hb hab
  exact e.injOn ha hb (((hag a).trans hab).trans (hag b).symm)

private theorem compInj {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → W} (hf : HasInjNeighborhoods f)
    (hg : HasInjNeighborhoods g) (cf : Continuous f) :
    HasInjNeighborhoods (g ∘ f) := by
  intro x
  obtain ⟨U, hu, hx, hi⟩ := hf x
  obtain ⟨V, hv, hy, hj⟩ := hg (f x)
  refine ⟨U ∩ f ⁻¹' V, hu.inter (hv.preimage cf), ⟨hx, hy⟩, ?_⟩
  intro a ha b hb hab
  exact hi ha.1 hb.1 (hj ha.2 hb.2 hab)

/-- The inverse on the image of an injectivity neighborhood is continuous
because the original map is open. -/
private theorem localInverse {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (cf : Continuous f) (ho : IsOpenMap f)
    (hi : HasInjNeighborhoods f) (x : X) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ ∀ t, e t = f t := by
  classical
  obtain ⟨U, hU, hx, hu⟩ := hi x
  let g : Y → X := fun y => if h : y ∈ f '' U then Classical.choose h else x
  have spec (y : Y) (hy : y ∈ f '' U) : g y ∈ U ∧ f (g y) = y := by
    dsimp only [g]
    rw [dite_eq_left hy]
    exact Classical.choose_spec hy
  have left (z : X) (hz : z ∈ U) : g (f z) = z := by
    have h := spec (f z) ⟨z, hz, rfl⟩
    exact hu h.1 hz h.2
  have cg : ContinuousOn g (f '' U) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    change Tendsto g (𝓝 y) (𝓝 (g y))
    refine tendsto_def.mpr ?_
    intro V hV
    obtain ⟨W, hw, hwo, hwy⟩ := mem_nhds_iff.mp hV
    have hn : f '' (U ∩ W) ∈ 𝓝 y :=
      (ho _ (hU.inter hwo)).mem_nhds
        ⟨g y, ⟨(spec y hy).1, hwy⟩, (spec y hy).2⟩
    refine mem_of_superset hn ?_
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    change g (f z) ∈ V
    rw [left z hz]
    exact hw hz'
  let e : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := U
      target := f '' U
      map_source' := fun z hz => ⟨z, hz, rfl⟩
      map_target' := fun y hy => (spec y hy).1
      left_inv' := left
      right_inv' := fun y hy => (spec y hy).2
      open_source := hU
      open_target := ho _ hU
      continuousOn_toFun := cf.continuousOn
      continuousOn_invFun := cg }
  exact ⟨e, hx, fun _ => rfl⟩

/-- Local coordinates with values in the complex manifold P. -/
structure Coordinates (X P : Type u) [TopologicalSpace X] [TopologicalSpace P] where
  patch : X → OpenPartialHomeomorph X P
  base : ∀ x, x ∈ (patch x).source

namespace Coordinates

variable {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]

def IsLift (a : Coordinates X P) (f : X → P) : Prop :=
  ∀ x z, z ∈ (a.patch x).source → a.patch x z = f z

def IsQuotient (a : Coordinates X P) (π : P → X) : Prop :=
  ∀ x z, z ∈ (a.patch x).source → π (a.patch x z) = z

/-- Compose the P-valued charts with the given complex charts of P. -/
def refined (a : Coordinates X P) (E : Type v) [TopologicalSpace E]
    [ChartedSpace E P] : ChartedSpace E X where
  atlas := Set.range (fun x : X => (a.patch x).trans (chartAt E (a.patch x x)))
  chartAt := fun x => (a.patch x).trans (chartAt E (a.patch x x))
  mem_chart_source := fun x => ⟨a.base x, mem_chart_source E _⟩
  chart_mem_atlas := fun x => ⟨x, rfl⟩

/-- Holomorphicity of the changes of P-valued local coordinates. -/
def Compatible (a : Coordinates X P) (E : Type v)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E P] : Prop :=
  ∀ i j : X, ∀ z : P, z ∈ (a.patch i).target →
    (a.patch i).symm z ∈ (a.patch j).source →
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E)
        (fun t => a.patch j ((a.patch i).symm t)) z

end Coordinates

private theorem liftCharts {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    {f : X → P} (cf : Continuous f) (ho : IsOpenMap f) (hi : HasInjNeighborhoods f) :
    ∃ a : Coordinates X P, a.IsLift f := by
  let ex := localInverse cf ho hi
  exact ⟨⟨fun x => (ex x).choose, fun x => (ex x).choose_spec.1⟩,
    fun x z _ => (ex x).choose_spec.2 z⟩

private theorem quotientCharts {P Y : Type u} [TopologicalSpace P] [TopologicalSpace Y]
    {π : P → Y} (cp : Continuous π) (ho : IsOpenMap π)
    (hi : HasInjNeighborhoods π) (sp : Function.Surjective π) :
    ∃ b : Coordinates Y P, b.IsQuotient π := by
  have ex (y : Y) : ∃ e : OpenPartialHomeomorph Y P,
      y ∈ e.source ∧ ∀ z ∈ e.source, π (e z) = z := by
    obtain ⟨p, rfl⟩ := sp y
    obtain ⟨e, hp, he⟩ := localInverse cp ho hi p
    refine ⟨e.symm, ?_, ?_⟩
    · change π p ∈ e.target
      rw [← he p]
      exact e.map_source hp
    · intro z hz
      exact (he (e.symm z)).symm.trans (e.right_inv hz)
  exact ⟨⟨fun y => (ex y).choose, fun y => (ex y).choose_spec.1⟩,
    fun y => (ex y).choose_spec.2⟩

/-- Holomorphicity together with holomorphic inverses on open images. -/
def LocallyBiholomorphic (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] [ChartedSpace E Y] (f : X → Y) : Prop :=
  MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) f ∧
    ∀ x, ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ (∀ t, e t = f t) ∧
      ∀ y ∈ e.target, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm y

section Holomorphy

variable (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P Y X W : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [ChartedSpace E P] [LieGroup 𝓘(ℂ, E) ∞ P]
  [Group Y] [TopologicalSpace X] [TopologicalSpace W]

/-- Two continuous local lifts of the same projection differ locally by
one fixed translation. This supplies holomorphic transition functions. -/
private theorem sameProjection (π : P →* Y) (hπ : HasInjNeighborhoods π)
    (g : P → P) (x : P) (cg : ContinuousAt g x)
    (he : ∀ᶠ t in 𝓝 x, π (g t) = π t) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) g x := by
  let d := g x * x⁻¹
  have h0 : π (g x) = π x := he.self_of_nhds
  have hd : π d = 1 := by
    dsimp only [d]
    rw [map_mul, map_inv, h0, mul_inv_cancel]
  have hdx : d * x = g x := by
    simp only [d, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨U, ho, hm, hu⟩ := hπ (g x)
  have hm' : d * x ∈ U := by
    rw [hdx]
    exact hm
  have cd : ContinuousAt (fun t : P => d * t) x :=
    continuousAt_const.mul continuousAt_id
  have h1 : ∀ᶠ t in 𝓝 x, g t ∈ U := cg (ho.mem_nhds hm)
  have h2 : ∀ᶠ t in 𝓝 x, d * t ∈ U := cd (ho.mem_nhds hm')
  have hg : g =ᶠ[𝓝 x] (fun t => d * t) := by
    filter_upwards [he, h1, h2] with t ht ht1 ht2
    apply hu ht1 ht2
    rw [map_mul, hd, one_mul, ht]
  have hdiff : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun t : P => d * t) :=
    contMDiff_const.mul contMDiff_id
  have hh := (hdiff.mdifferentiable (by simp)) x
  exact hh.congr_of_eventuallyEq hg

private theorem chartComparison (π : P →* Y) (hπ : HasInjNeighborhoods π)
    (a : Coordinates X P) (b : Coordinates W P) (A : X → Y) (B : W → Y)
    (ha : ∀ x t, t ∈ (a.patch x).source → π (a.patch x t) = A t)
    (hb : ∀ y t, t ∈ (b.patch y).source → π (b.patch y t) = B t)
    (f : X → W) (x : X) (y : W) (z : P)
    (hz : z ∈ (a.patch x).target)
    (hm : f ((a.patch x).symm z) ∈ (b.patch y).source)
    (cf : ContinuousAt f ((a.patch x).symm z))
    (he : ∀ᶠ t in 𝓝 ((a.patch x).symm z), B (f t) = A t) :
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E)
      (fun t => b.patch y (f ((a.patch x).symm t))) z := by
  let i := a.patch x
  let j := b.patch y
  have ci : ContinuousAt i.symm z := i.symm.continuousAt hz
  have cfi : ContinuousAt (f ∘ i.symm) z := cf.comp ci
  have cj : ContinuousAt j ((f ∘ i.symm) z) := j.continuousAt hm
  have cg : ContinuousAt (j ∘ (f ∘ i.symm)) z := cj.comp cfi
  have hn : ∀ᶠ t in 𝓝 z, f (i.symm t) ∈ j.source :=
    cfi (j.open_source.mem_nhds hm)
  have hn' : ∀ᶠ t in 𝓝 z, B (f (i.symm t)) = A (i.symm t) := ci.eventually he
  refine sameProjection E π hπ (fun t => j (f (i.symm t))) z cg ?_
  filter_upwards [i.open_target.mem_nhds hz, hn, hn'] with t ht ht' hcomm
  calc
    π (j (f (i.symm t))) = B (f (i.symm t)) := hb y _ ht'
    _ = A (i.symm t) := hcomm
    _ = π (i (i.symm t)) := (ha x _ (i.map_target ht)).symm
    _ = π t := congrArg π (i.right_inv ht)

private theorem compatibleOfProjection (π : P →* Y) (hπ : HasInjNeighborhoods π)
    (a : Coordinates X P) (A : X → Y)
    (ha : ∀ x t, t ∈ (a.patch x).source → π (a.patch x t) = A t) :
    a.Compatible E := by
  intro x y z hz hm
  exact chartComparison E π hπ a a A A ha ha (fun t => t) x y z hz hm
    continuousAt_id (Eventually.of_forall fun _ => rfl)

/-- In the refined complex coordinates the expression for the map is the
expression in P followed and preceded by the original charts of P. -/
private theorem holomorphicOver (π : P →* Y) (hπ : HasInjNeighborhoods π)
    (a : Coordinates X P) (b : Coordinates W P) (A : X → Y) (B : W → Y)
    (ha : ∀ x t, t ∈ (a.patch x).source → π (a.patch x t) = A t)
    (hb : ∀ y t, t ∈ (b.patch y).source → π (b.patch y t) = B t)
    (f : X → W) (x : X) (cf : ContinuousAt f x)
    (he : ∀ᶠ t in 𝓝 x, B (f t) = A t) :
    letI : ChartedSpace E X := a.refined E
    letI : ChartedSpace E W := b.refined E
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x := by
  letI : ChartedSpace E X := a.refined E
  letI : ChartedSpace E W := b.refined E
  have hx : (a.patch x).symm (a.patch x x) = x := (a.patch x).left_inv (a.base x)
  have hc := chartComparison E π hπ a b A B ha hb f x (f x) (a.patch x x)
    ((a.patch x).map_source (a.base x))
    (by rw [hx]; exact b.base (f x))
    (by rw [hx]; exact cf)
    (by rw [hx]; exact he)
  refine ⟨cf.continuousWithinAt, ?_⟩
  have hd := hc.2
  simp only [hx] at hd
  exact hd

private theorem localProjection [TopologicalSpace Y]
    (π : P →* Y) (hπ : HasInjNeighborhoods π)
    (Q : X → Y) (cQ : Continuous Q) (oQ : IsOpenMap Q)
    (iQ : HasInjNeighborhoods Q) (a : Coordinates X P) (b : Coordinates Y P)
    (ha : ∀ x t, t ∈ (a.patch x).source → π (a.patch x t) = Q t)
    (hb : b.IsQuotient π) :
    letI : ChartedSpace E X := a.refined E
    letI : ChartedSpace E Y := b.refined E
    LocallyBiholomorphic E Q := by
  letI : ChartedSpace E X := a.refined E
  letI : ChartedSpace E Y := b.refined E
  constructor
  · intro x
    exact holomorphicOver E π hπ a b Q (fun t => t) ha hb Q x
      cQ.continuousAt (Eventually.of_forall fun _ => rfl)
  · intro x
    obtain ⟨e, hx, he⟩ := localInverse cQ oQ iQ x
    refine ⟨e, hx, he, ?_⟩
    intro y hy
    refine holomorphicOver E π hπ b a (fun t => t) Q hb ha e.symm y
      (e.symm.continuousAt hy) ?_
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact (he (e.symm z)).symm.trans (e.right_inv hz)

end Holomorphy

/-- Algebraic descent uses constancy on fibers. On an inverse chart the
descended homomorphism agrees with the original map composed with that
holomorphic local inverse. -/
private theorem descent (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Type k) [NormedAddCommGroup B] [NormedSpace ℂ B]
    {X Y U : Type u} {H : Type r}
    [Group X] [TopologicalSpace X] [ChartedSpace E X]
    [Group Y] [TopologicalSpace Y] [ChartedSpace E Y]
    [Group U] [Group H] [TopologicalSpace H] [ChartedSpace B H]
    (Q : X →* Y) (onto : Function.Surjective Q) (hl : LocallyBiholomorphic E Q)
    (T : Subgroup U) (i : U →* X) (hk : Q.ker = T.map i)
    (F : X →* H) (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, B) F) :
    (∃! G : Y →* H, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, B) G ∧
      ∀ x, G (Q x) = F x) ↔ ∀ t ∈ T, F (i t) = 1 := by
  constructor
  · rintro ⟨G, ⟨_, hG⟩, _⟩ t ht
    have h1 : Q (i t) = 1 := by
      change i t ∈ Q.ker
      rw [hk]
      exact ⟨t, ht, rfl⟩
    rw [← hG, h1, map_one]
  · intro kill
    have hz (x : X) (hx : Q x = 1) : F x = 1 := by
      have hm : x ∈ T.map i := by
        rw [← hk]
        exact hx
      obtain ⟨t, ht, rfl⟩ := hm
      exact kill t ht
    have same (a b : X) (he : Q a = Q b) : F a = F b := by
      have h := hz (a * b⁻¹) (by rw [map_mul, map_inv, he, mul_inv_cancel])
      rw [map_mul, map_inv] at h
      exact mul_inv_eq_one.mp h
    let t : Y → X := fun y => (onto y).choose
    have ht (y : Y) : Q (t y) = y := (onto y).choose_spec
    let G : Y →* H :=
      { toFun := fun y => F (t y)
        map_one' := hz _ (ht 1)
        map_mul' := by
          intro y z
          rw [← map_mul F]
          apply same
          rw [ht, map_mul Q, ht, ht] }
    have hG (x : X) : G (Q x) = F x := same (t (Q x)) x (ht (Q x))
    refine ⟨G, ⟨?_, hG⟩, ?_⟩
    · intro y
      obtain ⟨x, hx⟩ := onto y
      obtain ⟨e, hm, he, hd⟩ := hl.2 x
      have hy : y ∈ e.target := by
        rw [← hx, ← he x]
        exact e.map_source hm
      have hag : (G : Y → H) =ᶠ[𝓝 y] (F ∘ e.symm) := by
        filter_upwards [e.open_target.mem_nhds hy] with z hz'
        have hr : Q (e.symm z) = z := (he (e.symm z)).symm.trans (e.right_inv hz')
        exact (congrArg G hr).symm.trans (hG (e.symm z))
      have hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, B) (F ∘ e.symm) y :=
        (hf (e.symm y)).comp y (hd y hy)
      exact hc.congr_of_eventuallyEq hag
    · intro G' hG'
      apply MonoidHom.ext
      intro y
      obtain ⟨x, rfl⟩ := onto y
      exact (hG'.2 x).trans (hG x).symm

/-- The subgroup A is P⁰, D is the comap of Z to A, and T is precisely
p⁻¹(D) under the inclusion of L. The existence clauses construct both
systems of charts. The remaining conclusions hold for every choice of
these lifted and quotient charts. Holomorphicity is complex manifold
differentiability in their refinements to the model vector space. -/
theorem coveringKernelAndDescent
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : Type w) [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [ChartedSpace E P] [IsManifold 𝓘(ℂ, E) ∞ P] [LieGroup 𝓘(ℂ, E) ∞ P]
    (Z : Subgroup P) (hZ : (Z : Set P).Finite)
    (central : ∀ z ∈ Z, ∀ g : P, g * z = z * g)
    [ConnectedSpace (P ⧸ Z)]
    (A : Subgroup P) (hA : (A : Set P) = connectedComponent (1 : P))
    (L : Subgroup A) [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace R L] [IsManifold 𝓘(ℝ, R) ∞ L] [LieGroup 𝓘(ℝ, R) ∞ L]
    (hD : Z.comap A.subtype ≤ L)
    {S U : Type u}
    [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [SimplyConnectedSpace S]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [SimplyConnectedSpace U]
    (q : S →* A) (cq : IsCoveringMap q) (sq : Function.Surjective q)
    (p : U →* L) (cp : IsCoveringMap p) (sp : Function.Surjective p)
    (i : U → S) (ci : Continuous i) (i1 : i 1 = 1)
    (hi : ∀ t, q (i t) = L.subtype (p t))
    (hpi : Function.Surjective
      (fundamentalGroupHomOfCovers p cp sp q cq sq (inclusion L)
        (basedLift q cq (L.subtype.comp p) i ci i1 hi) hi)) :
    letI : Z.Normal := normalOfCentral Z central
    let π := QuotientGroup.mk' Z
    let f := A.subtype.comp q
    let Q := π.comp f
    let D := Z.comap A.subtype
    let T := D.comap (L.subtype.comp p)
    let J := basedLift q cq (L.subtype.comp p) i ci i1 hi
    Function.Surjective Q ∧
    Q.ker = T.map J.toMonoidHom ∧
    (∃ a : Coordinates S P, a.IsLift f) ∧
    (∃ b : Coordinates (P ⧸ Z) P, b.IsQuotient π) ∧
    ∀ (a : Coordinates S P) (b : Coordinates (P ⧸ Z) P),
      a.IsLift f → b.IsQuotient π →
      a.Compatible E ∧ b.Compatible E ∧
      (letI : ChartedSpace E S := a.refined E
       letI : ChartedSpace E (P ⧸ Z) := b.refined E
       LocallyBiholomorphic E Q ∧
       ∀ (H : Type r) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
         (B : Type k) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
         [ChartedSpace B H] [IsManifold 𝓘(ℂ, B) ∞ H] [LieGroup 𝓘(ℂ, B) ∞ H]
         (F : S →* H), MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, B) F →
         ((∃! G : (P ⧸ Z) →* H, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, B) G ∧
            ∀ s, G (Q s) = F s) ↔ ∀ t ∈ T, F (i t) = 1)) := by
  letI : Z.Normal := normalOfCentral Z central
  let π : P →* P ⧸ Z := QuotientGroup.mk' Z
  let f : S →* P := A.subtype.comp q
  let Q : S →* P ⧸ Z := π.comp f
  let D := Z.comap A.subtype
  let T := D.comap (L.subtype.comp p)
  let J := basedLift q cq (L.subtype.comp p) i ci i1 hi
  have hπker (x : P) : π x = 1 ↔ x ∈ Z := by
    change (QuotientGroup.mk x : P ⧸ Z) = 1 ↔ x ∈ Z
    apply QuotientGroup.eq_one_iff
  have hqker : q.ker = p.ker.map J.toMonoidHom :=
    coverKernel p cp sp q cq sq (inclusion L) J hi hpi
  have hQker : Q.ker = T.map J.toMonoidHom :=
    enlargeKernel D L hD (π.comp A.subtype) (fun x => hπker x.val)
      q p J.toMonoidHom sp hi hqker
  have hπ : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  have hπi : HasInjNeighborhoods π :=
    finiteKernelInj π (hZ.subset fun x hx => (hπker x).mp hx)
  have cf : Continuous f := continuous_subtype_val.comp cq.continuous
  have ofm : IsOpenMap f :=
    (openInclusion (componentOpen E A hA)).comp cq.isLocalHomeomorph.isOpenMap
  have ifm : HasInjNeighborhoods f := by
    intro s
    obtain ⟨V, ho, hs, hv⟩ := coverInj cq s
    refine ⟨V, ho, hs, ?_⟩
    intro x hx y hy he
    exact hv hx hy (Subtype.ext he)
  have cQ : Continuous Q := hπ.continuous.comp cf
  have oQ : IsOpenMap Q := hπ.isOpenMap.comp ofm
  have iQ : HasInjNeighborhoods Q :=
    compInj (f := (f : S → P)) (g := (π : P → P ⧸ Z)) ifm hπi cf
  have onto : Function.Surjective Q := openOnto Q oQ
  refine ⟨onto, hQker, liftCharts cf ofm ifm,
    quotientCharts hπ.continuous hπ.isOpenMap hπi hπ.surjective, ?_⟩
  intro a b ha hb
  have hproj : ∀ x z, z ∈ (a.patch x).source → π (a.patch x z) = Q z :=
    fun x z hz => congrArg π (ha x z hz)
  refine ⟨compatibleOfProjection E π hπi a Q hproj,
    compatibleOfProjection E π hπi b (fun y => y) hb, ?_⟩
  letI : ChartedSpace E S := a.refined E
  letI : ChartedSpace E (P ⧸ Z) := b.refined E
  have hl : LocallyBiholomorphic E Q :=
    localProjection E π hπi Q cQ oQ iQ a b hproj hb
  refine ⟨hl, ?_⟩
  intro H gH tH topH sepH B nB sB dB cH mH lH F hF
  exact descent E B Q onto hl T J.toMonoidHom hQker F hF

end NzLean.Algebra.CentralQuotientCoverKernel

end
