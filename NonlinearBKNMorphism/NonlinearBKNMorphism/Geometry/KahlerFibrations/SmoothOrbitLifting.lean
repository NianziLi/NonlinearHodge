import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Lemma 4.19 (`lem:smooth_orbit_lifting`) in Associated relatively Kähler
bundles, source line 1697.

We use smooth finite-dimensional plots and continuous linear observations
for the convenient smooth structure of a Hausdorff Fréchet space.
The group and the source have their ordinary real manifold structures.

The proof uses the finite-coordinate inverse function argument of the
paper directly in charts of the group. We normalize the coordinates by
an implicit function. Maximality of their number forces the normalized
orbit maps to have zero derivative in the remaining directions. The
regular part of the resulting transverse slice is countable by second
countability. Connectedness then makes the normalized family constant.
This variant of the tangency argument constructs the correcting group
element directly, dispensing with the final differential equation.

The subsequent application in `lem:smooth_G_unitary_atlas` still requires
the smooth pullback action on the Fréchet space of smooth two-forms and
the smoothness of the family of forms in a local trivialization.
-/

noncomputable section

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology ContDiff Manifold

namespace NzLean.RelativelyKahlerFibrations
namespace Orbit419

variable {D V W : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness on a common neighborhood of the indicated point. -/
def SmoothNear (f : D → V) (a : D) : Prop :=
  ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x

private lemma nearEventually {X : Type*} [TopologicalSpace X] {a : X}
    {P : X → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨s, hs, ho, ha⟩ := mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds ha] with x hx
  exact mem_of_superset (ho.mem_nhds hx) hs

private lemma SmoothNear.point {f : D → V} {a : D} (h : SmoothNear f a) :
    ContDiffAt ℝ ∞ f a := by
  unfold SmoothNear at h
  exact h.self_of_nhds

private lemma globalNear {f : D → V} {a : D} (h : ContDiff ℝ ∞ f) :
    SmoothNear f a :=
  Filter.Eventually.of_forall fun _ => h.contDiffAt

private lemma SmoothNear.comp {g : V → W} {f : D → V} {a : D}
    (hg : SmoothNear g (f a)) (hf : SmoothNear f a) :
    SmoothNear (fun x => g (f x)) a := by
  have h : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ g (f x) :=
    hf.point.continuousAt.eventually hg
  unfold SmoothNear at hf ⊢
  filter_upwards [h, hf] with x hx hfx
  exact hx.comp x hfx

private lemma SmoothNear.pair {f : D → V} {g : D → W} {a : D}
    (hf : SmoothNear f a) (hg : SmoothNear g a) :
    SmoothNear (fun x => (f x, g x)) a := by
  unfold SmoothNear at hf hg ⊢
  filter_upwards [hf, hg] with x hx hy
  exact hx.prodMk hy

private lemma fstNear (a : V × D) :
    SmoothNear (fun z : V × D => z.1) a :=
  globalNear contDiff_fst

private lemma sndNear (a : V × D) :
    SmoothNear (fun z : V × D => z.2) a :=
  globalNear contDiff_snd

private lemma insertLeft (b : V) (x : D) :
    SmoothNear (fun z : D => (b, z)) x :=
  globalNear (contDiff_const.prodMk contDiff_id)

private lemma insertRight (b : V) (x : D) :
    SmoothNear (fun z : V => (z, x)) b :=
  globalNear (contDiff_id.prodMk contDiff_const)

private lemma injectiveDerivative {f : D → V} {g : V → D} {a : D}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a))
    (he : g ∘ f =ᶠ[𝓝 a] id) : Function.Injective (fderiv ℝ f a) := by
  have hl : Function.LeftInverse (fderiv ℝ g (f a)) (fderiv ℝ f a) := by
    intro w
    change ((fderiv ℝ g (f a)).comp (fderiv ℝ f a)) w = w
    rw [← fderiv_comp a hg hf, he.fderiv_eq, fderiv_id]
    rfl
  exact hl.injective

private lemma derivativeEquiv [FiniteDimensional ℝ D]
    (L : D →L[ℝ] D) (hi : Function.Injective L) :
    ∃ e : D ≃L[ℝ] D, (e : D →L[ℝ] D) = L := by
  have h : Function.Injective L.toLinearMap ↔ Function.Surjective L.toLinearMap := by
    apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    rfl
  let e := LinearEquiv.ofBijective L.toLinearMap ⟨hi, h.mp hi⟩
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- The smooth inverse exists on a whole neighborhood. The C¹ inverse
first gives invertibility of the differential at every nearby point. -/
private lemma neighborhoodInverse [FiniteDimensional ℝ D]
    {f : D → D} {a : D} (hf : SmoothNear f a)
    (hi : Function.Injective (fderiv ℝ f a)) :
    ∃ g : D → D, SmoothNear g (f a) ∧ g (f a) = a ∧
      (∀ᶠ x in 𝓝 a, g (f x) = x) ∧ (∀ᶠ y in 𝓝 (f a), f (g y) = y) := by
  let : CompleteSpace D := FiniteDimensional.completeSpace ℝ D
  obtain ⟨u, hu⟩ := derivativeEquiv _ hi
  have h := hf.point
  have hd : HasFDerivAt f (u : D →L[ℝ] D) a := by
    rw [hu]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  let e := h.toOpenPartialHomeomorph f hd (by simp)
  have ht : f a ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have h0 : e.symm (f a) = a := h.localInverse_apply_image hd (by simp)
  have hs : a ∈ e.source := by
    have hm := e.map_target ht
    rwa [h0] at hm
  have hg : ContDiffAt ℝ ∞ e.symm (f a) := h.to_localInverse hd (by simp)
  have hleft {x : D} (hx : x ∈ e.source) : e.symm ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact e.left_inv hz
  refine ⟨e.symm, ?_, h0, hleft hs, ?_⟩
  · have hg1 : ContDiffAt ℝ 1 e.symm (f a) := hg.of_le (by simp)
    have hgn : ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ 1 e.symm y := by
      apply hg1.eventually
      simp
    have hfn : SmoothNear f (e.symm (f a)) := by
      rw [h0]
      exact hf
    have hfe : ∀ᶠ y in 𝓝 (f a), ContDiffAt ℝ ∞ f (e.symm y) :=
      hg.continuousAt.eventually hfn
    unfold SmoothNear
    filter_upwards [e.open_target.mem_nhds ht, hgn, hfe] with y hy hgy hfy
    have hr : f (e.symm y) = y := e.right_inv hy
    have df := hfy.differentiableAt (by simp)
    have dg : DifferentiableAt ℝ e.symm (f (e.symm y)) := by
      rw [hr]
      exact hgy.differentiableAt (by simp)
    obtain ⟨v, hv⟩ := derivativeEquiv _
      (injectiveDerivative df dg (hleft (e.map_target hy)))
    have hd' : HasFDerivAt e (v : D →L[ℝ] D) (e.symm y) := by
      rw [hv]
      exact df.hasFDerivAt
    exact e.contDiffAt_symm hy hd' hfy
  · filter_upwards [e.open_target.mem_nhds ht] with y hy
    exact e.right_inv hy

private lemma triangularDerivative (f : V × D → V) (b : V) (x : D)
    (hf : SmoothNear f (b, x))
    (hi : Function.Injective (fderiv ℝ (fun t => f (t, x)) b)) :
    Function.Injective (fderiv ℝ (fun w : V × D => (f w, w.2)) (b, x)) := by
  let L := fderiv ℝ f (b, x)
  let J : V →L[ℝ] (V × D) :=
    (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] D)
  have hj : HasFDerivAt (fun t : V => (t, x)) J b := by
    unfold J
    apply HasFDerivAt.prodMk
    · exact (ContinuousLinearMap.id ℝ V).hasFDerivAt
    · apply hasFDerivAt_const
  have hd : HasFDerivAt f L (b, x) :=
    (hf.point.differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (fun t => f (t, x)) b = L.comp J :=
    (hd.comp b hj).fderiv
  have ha : fderiv ℝ (fun w : V × D => (f w, w.2)) (b, x) =
      L.prod (ContinuousLinearMap.snd ℝ V D) :=
    (hd.prodMk (ContinuousLinearMap.snd ℝ V D).hasFDerivAt).fderiv
  rw [he] at hi
  rw [ha]
  rintro ⟨s, u⟩ ⟨t, w⟩ h
  change (L (s, u), u) = (L (t, w), w) at h
  have huw : u = w := congrArg Prod.snd h
  subst w
  have hl : L (s, u) = L (t, u) := congrArg Prod.fst h
  have hdec (z : V) : L (z, u) = L (z, 0) + L (0, u) := by
    rw [← map_add, show (z, (0 : D)) + ((0 : V), u) = (z, u) from
      Prod.ext (add_zero z) (zero_add u)]
  rw [hdec s, hdec t] at hl
  have hst : s = t := hi (show L (s, 0) = L (t, 0) from add_right_cancel hl)
  exact Prod.ext hst rfl

/-- Invert the first coordinate, retaining the second as a parameter. -/
private lemma parameterInverse [FiniteDimensional ℝ V] [FiniteDimensional ℝ D]
    (f : V × D → V) (b : V) (x : D) (hf : SmoothNear f (b, x))
    (hi : Function.Injective (fderiv ℝ (fun t => f (t, x)) b)) :
    ∃ c : V × D → V, SmoothNear c (f (b, x), x) ∧ c (f (b, x), x) = b ∧
      (∀ᶠ w in 𝓝 (f (b, x), x), f (c w, w.2) = w.1) ∧
      (∀ᶠ w in 𝓝 (b, x), c (f w, w.2) = w.1) := by
  let F : V × D → V × D := fun w => (f w, w.2)
  have hF : SmoothNear F (b, x) := hf.pair (sndNear (b, x))
  obtain ⟨g, hg, hg0, hl, hr⟩ := neighborhoodInverse hF
    (triangularDerivative f b x hf hi)
  refine ⟨fun z => (g z).1, (fstNear (g (F (b, x)))).comp hg,
    congrArg Prod.fst hg0, ?_, ?_⟩
  · filter_upwards [hr] with z hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    change f (g z) = z.1 at h1
    change (g z).2 = z.2 at h2
    rw [← h2]
    exact h1
  · filter_upwards [hl] with z hz
    exact congrArg Prod.fst hz

private lemma normalize [FiniteDimensional ℝ V] [FiniteDimensional ℝ D]
    (f : V × D → V) (b : V) (x : D) (hf : SmoothNear f (b, x))
    (hid : ∀ᶠ t in 𝓝 b, f (t, x) = t) :
    ∃ c : V × D → V, SmoothNear c (b, x) ∧ c (b, x) = b ∧
      (∀ᶠ w in 𝓝 (b, x), f (c w, w.2) = w.1) ∧
      (∀ᶠ w in 𝓝 (b, x), c (f w, w.2) = w.1) := by
  have he : (fun t => f (t, x)) =ᶠ[𝓝 b] id := hid
  have hi : Function.Injective (fderiv ℝ (fun t => f (t, x)) b) := by
    rw [he.fderiv_eq, fderiv_id]
    exact fun _ _ h => h
  have h0 : f (b, x) = b := hid.self_of_nhds
  simpa only [h0] using parameterInverse f b x hf hi

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The continuous-linear-observation definition of a smooth Fréchet plot.
The neighborhood is common to all observations. -/
def TestPlot (z : D → E) (a : D) : Prop :=
  ∀ᶠ x in 𝓝 a, ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (q : E →L[ℝ] B),
      ContDiffAt ℝ ∞ (fun t => q (z t)) x

/-- Smoothness of a map to a Fréchet space, tested in source charts. -/
def SmoothFrechetMap (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Type*} [TopologicalSpace U] [ChartedSpace X U] (z : U → E) : Prop :=
  ∀ s : U, TestPlot (fun t => z ((chartAt X s).symm t)) (chartAt X s s)

/-- An ordinary smooth manifold-valued plot on a neighborhood. -/
def GroupPlot (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : Type*} [TopologicalSpace G] [ChartedSpace A G] (p : D → G) (a : D) : Prop :=
  ∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, A) ∞ p x

/-- Joint smoothness of the action in the finite-dimensional plot convention
for convenient calculus. The action need not be linear. -/
def SmoothFrechetAction (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : Type*) [TopologicalSpace G] [ChartedSpace A G]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [SMul G F] : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (p : X → G) (z : X → F) (x : X),
    GroupPlot A p x → TestPlot z x → TestPlot (fun t => p t • z t) x

private lemma TestPlot.test [FiniteDimensional ℝ V] {z : D → E} {a : D}
    (h : TestPlot z a) (q : E →L[ℝ] V) : SmoothNear (fun t => q (z t)) a := by
  unfold TestPlot at h
  unfold SmoothNear
  filter_upwards [h] with t ht
  exact ht V q

private lemma TestPlot.precomp {z : V → E} {f : D → V} {a : D}
    (hz : TestPlot z (f a)) (hf : SmoothNear f a) :
    TestPlot (fun t => z (f t)) a := by
  unfold TestPlot at hz ⊢
  have he := hf.point.continuousAt.eventually hz
  unfold SmoothNear at hf
  filter_upwards [he, hf] with t ht hft
  intro B _ _ _ q
  exact (ht B q).comp t hft

private lemma fixedPlot (a : D) (y : E) : TestPlot (fun _ : D => y) a := by
  unfold TestPlot
  apply Filter.Eventually.of_forall
  intro t B _ _ _ q
  exact contDiffAt_const

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {G : Type*} [TopologicalSpace G] [ChartedSpace A G]

private lemma GroupPlot.point {p : D → G} {a : D} (h : GroupPlot A p a) :
    ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, A) ∞ p a := by
  unfold GroupPlot at h
  exact h.self_of_nhds

private lemma GroupPlot.near {p : D → G} {a : D} (h : GroupPlot A p a) :
    ∀ᶠ t in 𝓝 a, GroupPlot A p t := by
  unfold GroupPlot at h ⊢
  exact nearEventually h

private lemma GroupPlot.comp {p : V → G} {f : D → V} {a : D}
    (hp : GroupPlot A p (f a)) (hf : SmoothNear f a) :
    GroupPlot A (fun t => p (f t)) a := by
  unfold GroupPlot at hp ⊢
  have he := hf.point.continuousAt.eventually hp
  unfold SmoothNear at hf
  filter_upwards [he, hf] with t ht hft
  exact ht.comp t (contMDiffAt_iff_contDiffAt.mpr hft)

private lemma groupConst (g : G) (a : D) : GroupPlot A (fun _ : D => g) a := by
  unfold GroupPlot
  exact Filter.Eventually.of_forall fun _ => contMDiffAt_const

private lemma chartSmooth [IsManifold 𝓘(ℝ, A) ∞ G] (g : G) :
    ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (chartAt A g) (chartAt A g).source := by
  apply contMDiffOn_chart

private lemma inverseChart [IsManifold 𝓘(ℝ, A) ∞ G] (g : G) :
    GroupPlot A (chartAt A g).symm (chartAt A g g) := by
  let e := chartAt A g
  have h : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ e.symm e.target := by
    apply contMDiffOn_chart_symm
  have ht : e g ∈ e.target := e.map_source (mem_chart_source A g)
  unfold GroupPlot
  filter_upwards [e.open_target.mem_nhds ht] with x hx
  exact h.contMDiffAt (e.open_target.mem_nhds hx)

variable [Group G]

private lemma GroupPlot.mul [LieGroup 𝓘(ℝ, A) ∞ G] {p r : D → G} {a : D}
    (hp : GroupPlot A p a) (hr : GroupPlot A r a) :
    GroupPlot A (fun t => p t * r t) a := by
  unfold GroupPlot at hp hr ⊢
  filter_upwards [hp, hr] with t ht hu
  exact ht.mul hu

private lemma GroupPlot.inv [LieGroup 𝓘(ℝ, A) ∞ G] {p : D → G} {a : D}
    (hp : GroupPlot A p a) :
    GroupPlot A (fun t => (p t)⁻¹) a := by
  unfold GroupPlot at hp ⊢
  filter_upwards [hp] with t ht
  exact ht.inv

/-- A local right inverse for finite linear orbit coordinates. -/
def CoordinateSection (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {H : Type*} [TopologicalSpace H] [ChartedSpace B H] [SMul H E]
    (y : E) (q : E →L[ℝ] V) (p : V → H) (b : V) : Prop :=
  GroupPlot B p b ∧ ∀ᶠ t in 𝓝 b, q (p t • y) = t

/-- There are no orbit coordinates of dimension one greater. -/
def NoExtension (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (H : Type*) [TopologicalSpace H] [ChartedSpace B H] [SMul H E]
    (y : E) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ¬ ∃ (q : E →L[ℝ] (ℝ × X)) (p : ℝ × X → H) (a : ℝ × X),
    CoordinateSection B y q p a

variable [MulAction G E]

private lemma rankBound [LieGroup 𝓘(ℝ, A) ∞ G]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    (H : SmoothFrechetAction A G E) {y : E} {q : E →L[ℝ] V} {p : V → G} {b : V}
    (hp : CoordinateSection A y q p b) : Module.finrank ℝ V ≤ Module.finrank ℝ A := by
  let e := chartAt A (p b)
  let k : V → A := fun v => e (p v)
  let r : A → V := fun x => q (e.symm x • y)
  have hs : p b ∈ e.source := mem_chart_source A (p b)
  have hpc := hp.1.point
  have hk : ContDiffAt ℝ ∞ k b := by
    have hce : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ e (p b) :=
      (chartSmooth (A := A) (p b)).contMDiffAt (e.open_source.mem_nhds hs)
    exact contMDiffAt_iff_contDiffAt.mp (hce.comp b hpc)
  have he : GroupPlot A e.symm (k b) := inverseChart (A := A) (p b)
  have hr : SmoothNear r (k b) :=
    (H A e.symm (fun _ => y) (k b) he (fixedPlot (k b) y)).test q
  have hsrc : ∀ᶠ g in 𝓝 (p b), g ∈ e.source := e.open_source.mem_nhds hs
  have hl : r ∘ k =ᶠ[𝓝 b] id := by
    filter_upwards [hpc.continuousAt.eventually hsrc, hp.2] with t ht ht'
    change q (e.symm (e (p t)) • y) = t
    rw [e.left_inv ht]
    exact ht'
  have hi := injectiveDerivative (hk.differentiableAt (by simp))
    (hr.point.differentiableAt (by simp)) hl
  have hi' : Function.Injective (fderiv ℝ k b).toLinearMap := hi
  exact LinearMap.finrank_le_finrank_of_injective hi'

/-- Choose the coordinates by successive enlargement. The differential of
any coordinate section injects into the model vector space of the group. -/
private lemma fullRank [LieGroup 𝓘(ℝ, A) ∞ G] [FiniteDimensional ℝ A]
    (H : SmoothFrechetAction A G E) (y : E) {P : Prop}
    (step : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
      [FiniteDimensional ℝ B] (q : E →L[ℝ] B) (p : B → G) (b : B),
      CoordinateSection A y q p b → NoExtension A G y B → P) : P := by
  have aux : ∀ (n : ℕ) (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
      [FiniteDimensional ℝ B] (q : E →L[ℝ] B) (p : B → G) (b : B),
      CoordinateSection A y q p b →
      Module.finrank ℝ A ≤ Module.finrank ℝ B + n → P := by
    intro n
    induction n with
    | zero =>
      intro B _ _ _ q p b hp hdim
      apply step B q p b hp
      unfold NoExtension
      rintro ⟨q', p', b', hp'⟩
      have h := rankBound H hp'
      rw [Module.finrank_prod, Module.finrank_self] at h
      omega
    | succ n ih =>
      intro B _ _ _ q p b hp hdim
      by_cases h : NoExtension A G y B
      · exact step B q p b hp h
      · unfold NoExtension at h
        obtain ⟨q', p', b', hp'⟩ := not_not.mp h
        apply ih (ℝ × B) q' p' b' hp'
        rw [Module.finrank_prod, Module.finrank_self]
        omega
  refine aux (Module.finrank ℝ A) (Fin 0 → ℝ) 0 (fun _ => 1) 0 ?_ ?_
  · refine ⟨groupConst (1 : G) 0, ?_⟩
    apply Filter.Eventually.of_forall
    intro w
    funext i
    exact Fin.elim0 i
  · omega

/-- A nonzero derivative along a normalized curve would supply one more
independent continuous linear observation by the inverse function theorem. -/
private lemma transverseDerivative [FiniteDimensional ℝ V]
    (H : SmoothFrechetAction A G E) {y : E} (hm : NoExtension A G y V)
    (q : E →L[ℝ] V) (l : E →L[ℝ] ℝ)
    {p : ℝ × V → G} {t : ℝ} {b : V} (hp : GroupPlot A p (t, b))
    (hq : ∀ᶠ w in 𝓝 (t, b), q (p w • y) = w.2) :
    deriv (fun s : ℝ => l (p (s, b) • y)) t = 0 := by
  by_contra hn
  let f : ℝ × V → ℝ := fun w => l (p w • y)
  have hf : SmoothNear f (t, b) :=
    (H (ℝ × V) p (fun _ => y) (t, b) hp (fixedPlot (t, b) y)).test l
  let L := fderiv ℝ (fun s : ℝ => f (s, b)) t
  have hn' : L 1 ≠ 0 := hn
  have hi : Function.Injective (fderiv ℝ (fun s : ℝ => f (s, b)) t) := by
    intro u v he
    have hL (s : ℝ) : L s = s * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul s (1 : ℝ)
    change L u = L v at he
    rw [hL u, hL v] at he
    exact mul_right_cancel₀ hn' he
  obtain ⟨c, hc, hc0, hr, _⟩ := parameterInverse f t b hf hi
  let a : ℝ × V := (f (t, b), b)
  let j : ℝ × V → ℝ × V := fun w => (c w, w.2)
  have hj : SmoothNear j a := hc.pair (sndNear a)
  have ha : j a = (t, b) := Prod.ext hc0 rfl
  have hp' : GroupPlot A p (j a) := by rw [ha]; exact hp
  have hq' : ∀ᶠ w in 𝓝 (j a), q (p w • y) = w.2 := by rw [ha]; exact hq
  have he := hj.point.continuousAt.eventually hq'
  apply hm
  refine ⟨l.prod q, fun w => p (j w), a, hp'.comp hj, ?_⟩
  filter_upwards [hr, he] with w hw hw'
  exact Prod.ext hw hw'

variable [SeparatingDual ℝ E]

private lemma separate {x y : E} (h : x ≠ y) :
    ∃ l : E →L[ℝ] ℝ, l x ≠ l y := by
  have he : ∃ l : E →L[ℝ] ℝ, l (x - y) ≠ 0 := by
    apply SeparatingDual.exists_ne_zero
    exact sub_ne_zero.mpr h
  obtain ⟨l, hl⟩ := he
  refine ⟨l, fun hxy => hl ?_⟩
  rw [map_sub, hxy, sub_self]

/-- Constancy in the transverse variables, proved on line segments in a ball. -/
private lemma flatSlice [FiniteDimensional ℝ V] [FiniteDimensional ℝ D]
    (H : SmoothFrechetAction A G E) {y : E} (hm : NoExtension A G y V)
    (q : E →L[ℝ] V) {p : V × D → G} {b : V} {a : D}
    (hp : GroupPlot A p (b, a))
    (hq : ∀ᶠ w in 𝓝 (b, a), q (p w • y) = w.1) :
    ∀ᶠ z in 𝓝 a, p (b, z) • y = p (b, a) • y := by
  have hu : ∀ᶠ z in 𝓝 a, GroupPlot A p (b, z) ∧
      (∀ᶠ w in 𝓝 (b, z), q (p w • y) = w.1) :=
    (insertLeft b a).point.continuousAt.eventually (hp.near.and (nearEventually hq))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [Metric.ball_mem_nhds a hr] with z hz
  by_contra hne
  obtain ⟨l, hl⟩ := separate hne
  let path : ℝ → D := fun s => (1 - s) • a + s • z
  have hpath : ContDiff ℝ ∞ path :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : path s ∈ Metric.ball a r :=
    (convex_ball a r) (Metric.mem_ball_self hr) hz (sub_nonneg.mpr hs.2)
      hs.1 (sub_add_cancel 1 s)
  have hloc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      GroupPlot A p (b, path s) ∧
      (∀ᶠ w in 𝓝 (b, path s), q (p w • y) = w.1) :=
    hball (hseg s hs)
  let j : ℝ × V → V × D := fun w => (w.2, path w.1)
  let R : ℝ × V → G := fun w => p (j w)
  have hj (s : ℝ) : SmoothNear j (s, b) :=
    (sndNear (s, b)).pair ((globalNear (a := s) hpath).comp (fstNear (s, b)))
  have hR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : GroupPlot A R (s, b) :=
    GroupPlot.comp (p := p) (f := j) (a := (s, b)) (hloc s hs).1 (hj s)
  let f : ℝ → ℝ := fun s => l (R (s, b) • y)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ f s := by
    have hg : GroupPlot A (fun u : ℝ => R (u, b)) s :=
      GroupPlot.comp (p := R) (f := fun u : ℝ => (u, b)) (a := s)
        (hR s hs) (insertRight s b)
    exact ((H ℝ _ _ s hg (fixedPlot s y)).test l).point.differentiableAt (by simp)
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hfd : DifferentiableOn ℝ f (Ioo (0 : ℝ) 1) :=
    fun s hs => (hd s ⟨hs.1.le, hs.2.le⟩).differentiableWithinAt
  obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope f zero_lt_one hfc hfd
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hR' : ∀ᶠ w in 𝓝 (t, b), q (R w • y) = w.2 :=
    (hj t).point.continuousAt.eventually (hloc t ht').2
  have hzero : deriv f t = 0 := transverseDerivative H hm q l (hR t ht') hR'
  have hends : f 1 ≠ f 0 := by simpa [f, R, j, path] using hl
  have hnonzero : deriv f t ≠ 0 := by
    rw [hder]
    simpa [slope] using sub_ne_zero.mpr hends
  exact hnonzero hzero

variable [LieGroup 𝓘(ℝ, A) ∞ G]

/-- Near each regular point of a coordinate level, all group elements in
that level have the same orbit value. -/
private lemma isolate [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    (H : SmoothFrechetAction A G E) {y : E} (hm : NoExtension A G y V)
    (q : E →L[ℝ] V) (b : V) (g : G) (p : V → G)
    (hp : GroupPlot A p b) (hb : p b = 1)
    (hs : ∀ᶠ t in 𝓝 b, q (p t • (g • y)) = t) :
    ∀ᶠ h in 𝓝 g, q (h • y) = b → h • y = g • y := by
  let e := chartAt A g
  let a := e g
  have hsrc : g ∈ e.source := mem_chart_source A g
  have ha : e.symm a = g := e.left_inv hsrc
  have he : GroupPlot A e.symm a := inverseChart (A := A) g
  let k : V × A → G := fun w => p w.1 * e.symm w.2
  have hk : GroupPlot A k (b, a) :=
    (hp.comp (fstNear (b, a))).mul (he.comp (sndNear (b, a)))
  let F : V × A → V := fun w => q (k w • y)
  have hF : SmoothNear F (b, a) :=
    (H (V × A) k (fun _ => y) (b, a) hk (fixedPlot (b, a) y)).test q
  have hid : ∀ᶠ t in 𝓝 b, F (t, a) = t := by
    filter_upwards [hs] with t ht
    change q ((p t * e.symm a) • y) = t
    rw [mul_smul, ha]
    exact ht
  obtain ⟨c, hc, hc0, hr, hl⟩ := normalize F b a hF hid
  let j : V × A → V × A := fun w => (c w, w.2)
  let T : V × A → G := fun w => k (j w)
  have hj : SmoothNear j (b, a) := hc.pair (sndNear (b, a))
  have hj0 : j (b, a) = (b, a) := Prod.ext hc0 rfl
  have hk' : GroupPlot A k (j (b, a)) := by rw [hj0]; exact hk
  have hT : GroupPlot A T (b, a) := hk'.comp hj
  have hq : ∀ᶠ w in 𝓝 (b, a), q (T w • y) = w.1 := hr
  have hflat := flatSlice H hm q hT hq
  have hleft : ∀ᶠ z in 𝓝 a, c (F (b, z), z) = b :=
    (insertLeft b a).point.continuousAt.eventually hl
  have hboth := (e.continuousAt hsrc).eventually (hflat.and hleft)
  have hTa : T (b, a) = g := by
    change p (c (b, a)) * e.symm a = g
    rw [hc0, hb, one_mul, ha]
  filter_upwards [hboth, e.open_source.mem_nhds hsrc] with h hh hhsrc
  intro hlevel
  have hFb : F (b, e h) = b := by
    change q ((p b * e.symm (e h)) • y) = b
    rw [hb, one_mul, e.left_inv hhsrc]
    exact hlevel
  have hcb : c (F (b, e h), e h) = b := hh.2
  rw [hFb] at hcb
  have hTh : T (b, e h) = h := by
    change p (c (b, e h)) * e.symm (e h) = h
    rw [hcb, hb, one_mul, e.left_inv hhsrc]
  have hfinal : T (b, e h) • y = T (b, a) • y := hh.1
  rwa [hTh, hTa] at hfinal

/-- Restrict a countable dense set to the coordinate level. Each locally
constant orbit value on this level is attained on that dense set. -/
private lemma countableSlice [FiniteDimensional ℝ A] [FiniteDimensional ℝ V]
    [SecondCountableTopology G] (H : SmoothFrechetAction A G E)
    {y : E} (hm : NoExtension A G y V) (q : E →L[ℝ] V) (b : V) :
    ∃ S : Set E, S.Countable ∧ ∀ (g : G) (p : V → G), GroupPlot A p b →
      p b = 1 → (∀ᶠ t in 𝓝 b, q (p t • (g • y)) = t) → g • y ∈ S := by
  let T : Set G := {g | q (g • y) = b}
  obtain ⟨d, hc, hd⟩ := exists_countable_dense (↥T)
  let F : T → E := fun t => t.val • y
  refine ⟨F '' d, hc.image F, ?_⟩
  intro g p hp hp1 hs
  have hg : g ∈ T := by
    have hh := hs.self_of_nhds
    rw [hp1, one_smul] at hh
    exact hh
  let a : T := ⟨g, hg⟩
  have hlocal : ∀ᶠ t in 𝓝 a, F t = g • y := by
    have hv : ContinuousAt (fun t : T => t.val) a := continuous_subtype_val.continuousAt
    have hl := hv.eventually (isolate H hm q b g p hp hp1 hs)
    filter_upwards [hl] with t ht
    exact ht t.property
  obtain ⟨U, hU, hUo, ha⟩ := mem_nhds_iff.mp hlocal
  obtain ⟨t, ht, ht'⟩ := mem_closure_iff.mp (hd a) U hUo ha
  refine ⟨t, ?_, ?_⟩
  · assumption
  · apply hU
    assumption

/-- A continuous real-valued map with countable image on a connected set
has equal values at every pair of points in that set. -/
private lemma realCountableConst {Y : Type*} [TopologicalSpace Y]
    {s : Set Y} {f : Y → ℝ} {a b : Y}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (hc : (f '' s).Countable)
    (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  have hle : ∀ {u v : Y}, u ∈ s → v ∈ s → f v ≤ f u := by
    intro u v hu hv
    apply le_of_not_gt
    intro hlt
    have hi : (Ioo (f u) (f v)).Countable := by
      apply hc.mono
      intro z hz
      exact hs.intermediate_value hu hv hf ⟨hz.1.le, hz.2.le⟩
    have hzero : volume (Ioo (f u) (f v)) = 0 := hi.measure_zero volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
    exact (not_le.mpr (sub_pos.mpr hlt)) hzero
  exact le_antisymm (hle hb ha) (hle ha hb)

/-- Apply the scalar connectedness argument on a common ball in the plot
source, then use separation by continuous linear functionals. -/
private lemma plotCountableConst {z : D → E} {a : D} {S : Set E}
    (hz : TestPlot z a) (hc : S.Countable) (hm : ∀ᶠ t in 𝓝 a, z t ∈ S) :
    ∀ᶠ t in 𝓝 a, z t = z a := by
  unfold TestPlot at hz
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp (hz.and hm)
  filter_upwards [Metric.ball_mem_nhds a hr] with t ht
  by_contra hne
  obtain ⟨l, hl⟩ := separate hne
  let f : D → ℝ := fun x => l (z x)
  have hf : ContinuousOn f (Metric.ball a r) := by
    intro x hx
    exact ((hu hx).1 ℝ l).continuousAt.continuousWithinAt
  have hi : (f '' Metric.ball a r).Countable := by
    apply (hc.image l).mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨z x, (hu hx).2, rfl⟩
  have heq : f t = f a :=
    realCountableConst (Y := D) (s := Metric.ball a r) (f := f)
      (a := t) (b := a) (convex_ball a r).isPreconnected hf hi ht
      (Metric.mem_ball_self hr)
  exact hl heq

/-- Normalize the finite orbit coordinates of the given smooth family.
All the normalized values are regular points of the same level. -/
private lemma modelLift [FiniteDimensional ℝ A] [FiniteDimensional ℝ D]
    [SecondCountableTopology G] (H : SmoothFrechetAction A G E)
    (z : D → E) (x : D) (hz : TestPlot z x)
    (ho : ∀ t : D, ∃ g : G, z t = g • z x) :
    ∃ g : D → G, GroupPlot A g x ∧ g x = 1 ∧
      ∀ᶠ t in 𝓝 x, z t = g t • z x := by
  apply fullRank H (z x)
  intro B _ _ _ q p b hp hm
  let F : B × D → B := fun w => q (p w.1 • z w.2)
  have hgp : GroupPlot A (fun w : B × D => p w.1) (b, x) :=
    hp.1.comp (fstNear (b, x))
  have hzp : TestPlot (fun w : B × D => z w.2) (b, x) :=
    hz.precomp (sndNear (b, x))
  have hF : SmoothNear F (b, x) := (H (B × D) _ _ (b, x) hgp hzp).test q
  obtain ⟨c, hc, hc0, hr, _⟩ := normalize F b x hF hp.2
  let R : B × D → G := fun w => p (c w)
  have hpc : GroupPlot A p (c (b, x)) := by rw [hc0]; exact hp.1
  have hR : GroupPlot A R (b, x) := hpc.comp hc
  let k : D → G := fun t => R (b, t)
  have hk : GroupPlot A k x := hR.comp (insertLeft b x)
  have hnormalized : TestPlot (fun t => k t • z t) x := H D k z x hk hz
  obtain ⟨S, hSc, hS⟩ := countableSlice H hm q b
  have hq : ∀ᶠ w in 𝓝 (b, x), q (R w • z w.2) = w.1 := hr
  have hu : ∀ᶠ t in 𝓝 x, GroupPlot A R (b, t) ∧
      (∀ᶠ w in 𝓝 (b, t), q (R w • z w.2) = w.1) :=
    (insertLeft b x).point.continuousAt.eventually (hR.near.and (nearEventually hq))
  have hin : ∀ᶠ t in 𝓝 x, k t • z t ∈ S := by
    filter_upwards [hu] with t ht
    obtain ⟨g, hg⟩ := ho t
    have he : (k t * g) • z x = k t • z t := by rw [mul_smul, ← hg]
    let p' : B → G := fun u => R (u, t) * (k t)⁻¹
    have hp' : GroupPlot A p' b :=
      (GroupPlot.comp (p := R) (f := fun u : B => (u, t)) (a := b)
        ht.1 (insertRight b t)).mul (groupConst ((k t)⁻¹) b)
    have h1 : p' b = 1 := mul_inv_cancel (k t)
    rw [← he]
    apply hS (k t * g) p' hp' h1
    have hlevel : ∀ᶠ u in 𝓝 b, q (R (u, t) • z t) = u :=
      (insertRight b t).point.continuousAt.eventually ht.2
    filter_upwards [hlevel] with u hu'
    rw [he]
    change q ((R (u, t) * (k t)⁻¹) • (k t • z t)) = u
    rw [mul_smul, inv_smul_smul]
    exact hu'
  have hconst := plotCountableConst hnormalized hSc hin
  refine ⟨fun t => (k t)⁻¹ * k x, hk.inv.mul (groupConst (k x) x),
    inv_mul_cancel (k x), ?_⟩
  filter_upwards [hconst] with t ht
  change k t • z t = k x • z x at ht
  rw [mul_smul, ← ht, inv_smul_smul]

end Orbit419

open Orbit419

/-- Lemma 4.19. A smooth family in a single orbit of a real Lie group
acting on a Hausdorff Fréchet space admits a smooth local lift through the
identity at each prescribed base point. Second countability of the Lie group
is the convention underlying the paper's countable compact exhaustion.
Smoothness on the Fréchet target uses finite-dimensional plots. -/
theorem smoothOrbitLifting419
    {A X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace A G] [LieGroup 𝓘(ℝ, A) ∞ G]
    {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E] [MetrizableSpace E] [CompleteSpace E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [MulAction G E]
    {U : Type*} [TopologicalSpace U] [ChartedSpace X U] [IsManifold 𝓘(ℝ, X) ∞ U]
    (H : SmoothFrechetAction A G E) (η : U → E) (hη : SmoothFrechetMap X η)
    (horbit : ∃ y : E, ∀ s : U, ∃ g : G, η s = g • y) (s₀ : U) :
    ∃ W : Set U, IsOpen W ∧ s₀ ∈ W ∧ ∃ g : U → G,
      ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, A) ∞ g W ∧ g s₀ = 1 ∧
      ∀ s ∈ W, η s = g s • η s₀ := by
  let e := chartAt X s₀
  let a := e s₀
  let z : X → E := fun t => η (e.symm t)
  have hsrc : s₀ ∈ e.source := mem_chart_source X s₀
  have hz0 : z a = η s₀ := congrArg η (e.left_inv hsrc)
  obtain ⟨y, hy⟩ := horbit
  obtain ⟨g₀, hg₀⟩ := hy s₀
  have ho : ∀ t : X, ∃ g : G, z t = g • z a := by
    intro t
    obtain ⟨u, hu⟩ := hy (e.symm t)
    refine ⟨u * g₀⁻¹, ?_⟩
    rw [hz0, hg₀, mul_smul, inv_smul_smul]
    exact hu
  obtain ⟨p, hp, hp1, he⟩ := modelLift H z a (hη s₀) ho
  let g : U → G := fun s => p (e s)
  have hchart : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ e e.source :=
    chartSmooth (A := X) s₀
  have hw : ∀ᶠ s in 𝓝 s₀, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, A) ∞ g s ∧
      η s = g s • η s₀ := by
    unfold GroupPlot at hp
    have hnear := (e.continuousAt hsrc).eventually (hp.and he)
    filter_upwards [hnear, e.open_source.mem_nhds hsrc] with s hs hs'
    refine ⟨hs.1.comp s (hchart.contMDiffAt (e.open_source.mem_nhds hs')), ?_⟩
    have hzs : z (e s) = η s := congrArg η (e.left_inv hs')
    exact hzs.symm.trans (hs.2.trans (congrArg (fun w => g s • w) hz0))
  obtain ⟨W, hW, hWo, hs₀⟩ := mem_nhds_iff.mp hw
  refine ⟨W, hWo, hs₀, g, ?_, hp1, ?_⟩
  · intro s hs
    exact (hW hs).1.contMDiffWithinAt
  · intro s hs
    exact (hW hs).2

end NzLean.RelativelyKahlerFibrations

end