import NonlinearBKNMorphism.Geometry.HolomorphicConnections.InducedPureConnection
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Li–Sheng, arXiv:2602.13838v3, §2, proof of Proposition 2.24.
We use the real tangent spaces, vertical complex structure and smooth
trivializations of Bundle214. The two equations for a compatible
trivialization say that its fiber map and inverse intertwine the given
vertical complex structure with multiplication by I in fiber coordinates.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.ProductCoordinates

universe u

section Calculus

lemma pull_near {M : Type*} {N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {g : M → N} {x : M} {p : N → Prop} (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 (g x), p y) : ∀ᶠ t in 𝓝 x, p (g t) :=
  (show Tendsto g (𝓝 x) (𝓝 (g x)) from hg).eventually h

lemma enters {M : Type*} {N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {g : M → N} {x : M} {s : Set N} (hg : ContinuousAt g x)
    (hs : IsOpen s) (hx : g x ∈ s) : ∀ᶠ t in 𝓝 x, g t ∈ s :=
  pull_near (p := fun y => y ∈ s) hg (hs.mem_nhds hx)

/-- The real manifold differential in the model spaces representing the tangents. -/
def dr (E : Type*) (F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} {N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N] (g : M → N) (x : M) : E →ₗ[ℝ] F :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap

variable {E : Type*} {F : Type*} {H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M : Type*} {N : Type*} {P : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace E M] [ChartedSpace F N] [ChartedSpace H P]

lemma dr_comp {r : M → N} {q : N → P} {x : M}
    (hq : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,H) ∞ q (r x))
    (hr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ r x) (v : E) :
    dr E H (q ∘ r) x v = dr F H q (r x) (dr E F r x v) := by
  unfold dr
  rw [mfderiv_comp x (hq.mdifferentiableAt (by simp))
    (hr.mdifferentiableAt (by simp))] <;> rfl

lemma dr_comp_at {r : M → N} {q : N → P} {x : M} {y : N}
    (e : r x = y) (hq : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,H) ∞ q y)
    (hr : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ r x) (v : E) :
    dr F H q y (dr E F r x v) = dr E H (q ∘ r) x v := by
  subst y
  exact (dr_comp hq hr v).symm

lemma dr_congr {r q : M → N} {x : M} (h : r =ᶠ[𝓝 x] q) (v : E) :
    dr E F r x v = dr E F q x v := by
  have he : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) r x = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) q x := by
    apply Filter.EventuallyEq.mfderiv_eq
    exact h
  unfold dr
  rw [he] <;> rfl

lemma dr_id {r : M → M} {x : M} (h : r =ᶠ[𝓝 x] id) (v : E) :
    dr E E r x v = v := by
  rw [dr_congr (F := E) h v]
  unfold dr
  rw [mfderiv_id] <;> rfl

lemma dr_model (q : E → F) (x v : E) : dr E F q x v = fderiv ℝ q x v := by
  unfold dr
  rw [mfderiv_eq_fderiv] <;> rfl

lemma partial_at {q : E × F → H} {s : E} {z : F}
    (h : ContDiffAt ℝ ∞ q (s,z)) (d : E) :
    fderiv ℝ (fun t => q (t,z)) s d = fderiv ℝ q (s,z) (d,0) :=
  DFunLike.congr_fun (((h.differentiableAt (by simp)).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) s z)).fderiv) d

end Calculus

section ComplexCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

lemma real_scale (r : ℝ) (v : V) : (r : ℂ) • v = r • v :=
  IsScalarTower.algebraMap_smul ℂ r v

lemma expand_scale (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  calc
    c • v = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • v :=
      congrArg (fun a : ℂ => a • v) (Complex.re_add_im c).symm
    _ = _ := by rw [add_smul, mul_smul, real_scale, real_scale]

/-- A real derivative satisfying the Cauchy–Riemann equation is a complex derivative. -/
lemma hol_of_real {q : V → V} {z : V} (h : DifferentiableAt ℝ q z)
    (hI : ∀ v, fderiv ℝ q z (Complex.I • v) = Complex.I • fderiv ℝ q z v) :
    DifferentiableAt ℂ q z := by
  let T := fderiv ℝ q z
  let L : V →L[ℂ] V :=
    { toFun := fun v => T v
      map_add' := fun v w => map_add T v w
      map_smul' := by
        intro c v
        change T (c • v) = c • T v
        have hi : T (Complex.I • v) = Complex.I • T v := hI v
        rw [expand_scale c v, map_add, map_smul, map_smul, hi,
          expand_scale c (T v)]
      cont := T.continuous }
  refine ⟨L, ?_⟩
  have hT := h.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO] at hT ⊢
  exact hT

end ComplexCalculus

def fiberCoordinate (V : Type*) [TopologicalSpace V]
    {X : Type*} {S : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Y]
    [ChartedSpace V Y] (e : OpenPartialHomeomorph X (S × Y)) (i : Y) (x : X) : V :=
  chartAt V i (e x).2

def fiberPoint (V : Type*) [TopologicalSpace V]
    {X : Type*} {S : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Y]
    [ChartedSpace V Y] (e : OpenPartialHomeomorph X (S × Y)) (i : Y)
    (s : S) (z : V) : X :=
  e.symm (s, (chartAt V i).symm z)

variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (B × V) X]
    {S : Type*} [TopologicalSpace S] [ChartedSpace B S]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y]
    {f : X → S}

/-- A chosen compatible atlas on the given complex fiber bundle.
The vertical tangent of the inverse fiber map is recorded as a vector
in the kernel of the actual bundle differential. -/
structure Atlas
    (G : NzLean.DifferentialGeometry.Bundle214.ComplexFiberBundle
      (B := B) (V := V) (Y := Y) f) (ι : Type*) where
  U : ι → Set S
  e : ι → OpenPartialHomeomorph X (S × Y)
  cover : ∀ s : S, ∃ a, s ∈ U a
  chart_spec : ∀ a, SmoothTrivialization (B := B) (V := V) f (U a) (e a)
  to_complex : ∀ (a : ι) (i : Y) (x : X), f x ∈ U a →
    (e a x).2 ∈ (chartAt V i).source → ∀ k : (proj G x).ker,
    dr (B × V) V (fiberCoordinate V (e a) i) x (G.J x k).val =
      Complex.I • dr (B × V) V (fiberCoordinate V (e a) i) x k.val
  from_complex : ∀ (a : ι) (i : Y) (s : S) (z : V), s ∈ U a →
    z ∈ (chartAt V i).target → ∀ w : V,
    ∃ k : (proj G (fiberPoint V (e a) i s z)).ker,
      dr V (B × V) (fiberPoint V (e a) i s) z w = k.val ∧
      dr V (B × V) (fiberPoint V (e a) i s) z (Complex.I • w) =
        (G.J (fiberPoint V (e a) i s z) k).val

variable {G : NzLean.DifferentialGeometry.Bundle214.ComplexFiberBundle
    (B := B) (V := V) (Y := Y) f} {ι : Type*}

lemma base_chart [IsManifold 𝓘(ℝ,B) ∞ S] (s : S) :
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chartAt B s) (chartAt B s).source := by
  apply contMDiffOn_chart

lemma inverse_base_chart [IsManifold 𝓘(ℝ,B) ∞ S] (s : S) :
    ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (chartAt B s).symm (chartAt B s).target := by
  apply contMDiffOn_chart_symm

namespace Atlas

variable (A : Atlas G ι)

/-- The inverse trivialization with the fiber point fixed. -/
def slice (a : ι) (y : Y) (s : S) : X := (A.e a).symm (s,y)

/-- The change from the a-trivialization to the b-trivialization. -/
def transition (b a : ι) (s : S) (y : Y) : Y := (A.e b (A.slice a y s)).2

def changeIn (b a : ι) (j i : Y) (s : S) (z : V) : V :=
  fiberCoordinate V (A.e b) j (fiberPoint V (A.e a) i s z)

lemma mem_source (a : ι) {x : X} (ha : f x ∈ A.U a) : x ∈ (A.e a).source := by
  rw [(A.chart_spec a).source_eq]
  exact ha

lemma mem_target (a : ι) {s : S} (ha : s ∈ A.U a) (y : Y) :
    (s,y) ∈ (A.e a).target := by
  rw [(A.chart_spec a).target_eq]
  exact ⟨ha, Set.mem_univ y⟩

lemma slice_proj (a : ι) {s : S} (ha : s ∈ A.U a) (y : Y) :
    f (A.slice a y s) = s := by
  have ht := A.mem_target a ha y
  have he := (A.chart_spec a).over_base _ ((A.e a).map_target ht)
  exact he.symm.trans (congrArg Prod.fst ((A.e a).right_inv ht))

lemma slice_value (a : ι) {s : S} (ha : s ∈ A.U a) (y : Y) :
    (A.e a (A.slice a y s)).2 = y :=
  congrArg Prod.snd ((A.e a).right_inv (A.mem_target a ha y))

lemma slice_back (a : ι) {x : X} (ha : f x ∈ A.U a) :
    A.slice a (A.e a x).2 (f x) = x := by
  have hx := A.mem_source a ha
  unfold slice
  rw [← (A.chart_spec a).over_base x hx]
  exact (A.e a).left_inv hx

lemma point_back (a : ι) (i : Y) {x : X} (ha : f x ∈ A.U a)
    (hi : (A.e a x).2 ∈ (chartAt V i).source) :
    fiberPoint V (A.e a) i (f x) (fiberCoordinate V (A.e a) i x) = x := by
  unfold fiberPoint fiberCoordinate
  rw [(chartAt V i).left_inv hi]
  exact A.slice_back a ha

lemma transition_symm (b a : ι) {s : S} (hb : s ∈ A.U b) (ha : s ∈ A.U a)
    (y : Y) : A.transition b a s (A.transition a b s y) = y := by
  let x := A.slice b y s
  have he : f x = s := A.slice_proj b hb y
  have hx : f x ∈ A.U a := by rw [he]; exact ha
  have hk := A.slice_back a hx
  rw [he] at hk
  change (A.e b (A.slice a (A.e a x).2 s)).2 = y
  rw [hk]
  exact A.slice_value b hb y

lemma smooth_coord (a : ι) (i : Y) {x : X} (ha : f x ∈ A.U a)
    (hi : (A.e a x).2 ∈ (chartAt V i).source) :
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ (fiberCoordinate V (A.e a) i) x := by
  have hx := A.mem_source a ha
  have he := (A.e a).continuousAt hx
  let s := (A.e a x).1
  have h₀ : ∀ᶠ t in 𝓝 x, t ∈ (A.e a).source := (A.e a).open_source.mem_nhds hx
  have h₁ := enters he.fst (chartAt B s).open_source (mem_chart_source B s)
  have h₂ := enters he.snd (chartAt V i).open_source hi
  have h : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞
      (fun t : X => (chartAt B s (A.e a t).1, chartAt V i (A.e a t).2)) x :=
    ((A.chart_spec a).forward_smooth s i).contMDiffAt (h₀.and (h₁.and h₂))
  have hp : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ (fun p : B × V => p.2)
      (chartAt B s (A.e a x).1, chartAt V i (A.e a x).2) :=
    contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have hproj := hp.comp x h
  exact hproj

lemma inverse_model (a : ι) (i : Y) {s : S} {z : V} (ha : s ∈ A.U a)
    (hz : z ∈ (chartAt V i).target) :
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞
      (fun w : B × V => fiberPoint V (A.e a) i ((chartAt B s).symm w.1) w.2)
      (chartAt B s s,z) := by
  let c := chartAt B s
  have hs : s ∈ c.source := mem_chart_source B s
  have ht := c.map_source hs
  have hf : ContinuousAt (fun w : B × V => w.1) (c s,z) := continuous_fst.continuousAt
  have hv : ContinuousAt (fun w : B × V => w.2) (c s,z) := continuous_snd.continuousAt
  have hk : ContinuousAt (fun w : B × V => c.symm w.1) (c s,z) :=
    (c.symm.continuousAt ht).tendsto.comp hf.tendsto
  have hu : c.symm (c s) ∈ A.U a := by rw [c.left_inv hs]; exact ha
  have h₁ := enters hf c.open_target ht
  have h₂ := enters hv (chartAt V i).open_target hz
  have h₃ := enters hk (A.chart_spec a).open_base hu
  refine ((A.chart_spec a).inverse_smooth s i).contMDiffAt ?_
  filter_upwards [h₁,h₂,h₃] with w hw hv' hu'
  exact ⟨hw,hv',A.mem_target a hu' _⟩

variable [IsManifold 𝓘(ℝ,B) ∞ S]

lemma smooth_slice (a : ι) (y : Y) {s : S} (ha : s ∈ A.U a) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ (A.slice a y) s := by
  let c := chartAt B s
  let z := chartAt V y y
  have hs : s ∈ c.source := mem_chart_source B s
  have hy : y ∈ (chartAt V y).source := mem_chart_source V y
  have hz : z ∈ (chartAt V y).target := (chartAt V y).map_source hy
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c s :=
    (base_chart (B := B) s).contMDiffAt (c.open_source.mem_nhds hs)
  have hp : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B × V) ∞ (fun u : B => (u,z)) (c s) :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.prodMk contDiffAt_const)
  apply ((A.inverse_model a y ha hz).comp s (hp.comp s hc)).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hs] with t ht
  change (A.e a).symm (t,y) =
    (A.e a).symm (c.symm (c t), (chartAt V y).symm (chartAt V y y))
  rw [c.left_inv ht, (chartAt V y).left_inv hy]

lemma smooth_param (a : ι) (i : Y) {k : B → S} {t : B} {z : V}
    (hk : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k t) (ha : k t ∈ A.U a)
    (hz : z ∈ (chartAt V i).target) :
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞
      (fun p : B × V => fiberPoint V (A.e a) i (k p.1) p.2) (t,z) := by
  let c := chartAt B (k t)
  have hs : k t ∈ c.source := mem_chart_source B (k t)
  have hc : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ c (k t) :=
    (base_chart (B := B) (k t)).contMDiffAt (c.open_source.mem_nhds hs)
  have hck : ContDiffAt ℝ ∞ (fun u : B => c (k u)) t :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp t hk)
  have hp : ContDiffAt ℝ ∞ (fun p : B × V => (c (k p.1),p.2)) (t,z) :=
    (hck.comp (t,z) contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt
  have hkm : ContinuousAt (fun p : B × V => k p.1) (t,z) :=
    hk.continuousAt.comp continuous_fst.continuousAt
  apply ((A.inverse_model a i ha hz).comp (t,z)
    (contMDiffAt_iff_contDiffAt.mpr hp)).congr_of_eventuallyEq
  filter_upwards [enters hkm c.open_source hs] with p h
  change fiberPoint V (A.e a) i (k p.1) p.2 =
    fiberPoint V (A.e a) i (c.symm (c (k p.1))) p.2
  rw [c.left_inv h]

lemma smooth_point (a : ι) (i : Y) {s : S} {z : V} (ha : s ∈ A.U a)
    (hz : z ∈ (chartAt V i).target) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,B × V) ∞ (fiberPoint V (A.e a) i s) z := by
  have hk : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (fun _ : B => s) 0 := contMDiffAt_const
  have hp : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,B × V) ∞ (fun w : V => ((0 : B),w)) z :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  exact (A.smooth_param a i hk ha hz).comp z hp

lemma smooth_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ι) (i : Y) {k : B → S} {t : B} {z : V} {q : X → F}
    (hk : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k t) (ha : k t ∈ A.U a)
    (hz : z ∈ (chartAt V i).target)
    (hq : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,F) ∞ q (fiberPoint V (A.e a) i (k t) z)) :
    ContDiffAt ℝ ∞ (fun p : B × V => q (fiberPoint V (A.e a) i (k p.1) p.2))
      (t,z) :=
  contMDiffAt_iff_contDiffAt.mp (hq.comp (t,z) (A.smooth_param a i hk ha hz))

/-- The real product lift is the derivative of the constant-fiber section. -/
def horizontal (a : ι) (x : X) : B →ₗ[ℝ] RealT B V x :=
  dr B (B × V) (A.slice a (A.e a x).2) (f x)

lemma read_horizontal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace F M]
    (a : ι) {x : X} {q : X → M} (ha : f x ∈ A.U a)
    (hq : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,F) ∞ q x) (d : B) :
    dr (B × V) F q x (A.horizontal a x d) =
      dr B F (q ∘ A.slice a (A.e a x).2) (f x) d :=
  dr_comp_at (A.slice_back a ha) hq (A.smooth_slice a (A.e a x).2 ha) d

lemma horizontal_proj (a : ι) {x : X} (ha : f x ∈ A.U a) (d : B) :
    proj G x (A.horizontal a x d) = d := by
  change dr (B × V) B f x (A.horizontal a x d) = d
  rw [A.read_horizontal a ha (G.smooth x)]
  apply dr_id
  filter_upwards [(A.chart_spec a).open_base.mem_nhds ha] with t ht
  exact A.slice_proj a ht (A.e a x).2

/-- Expression of a product lift in any smooth total coordinate system.
Only the first variable of the inverse trivialization is differentiated. -/
lemma chart_derivative (a : ι) (i : Y) {x : X} {q : X → B × V}
    {k : B → S} {t : B} (ha : f x ∈ A.U a)
    (hi : (A.e a x).2 ∈ (chartAt V i).source)
    (hq : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q x)
    (hk : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k t) (e : k t = f x) (d : B) :
    dr (B × V) (B × V) q x (A.horizontal a x (dr B B k t d)) =
      fderiv ℝ (fun p : B × V => q (fiberPoint V (A.e a) i (k p.1) p.2))
        (t,fiberCoordinate V (A.e a) i x) (d,0) := by
  let z := fiberCoordinate V (A.e a) i x
  have hz : z ∈ (chartAt V i).target := (chartAt V i).map_source hi
  have ht : k t ∈ A.U a := by rw [e]; exact ha
  have hp : fiberPoint V (A.e a) i (k t) z = x := by
    rw [e]
    exact A.point_back a i ha hi
  have hq' : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q
      (fiberPoint V (A.e a) i (k t) z) := by rw [hp]; exact hq
  have hR := A.smooth_read a i hk ht hz hq'
  have hq'' : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) ∞ q
      (A.slice a (A.e a x).2 (f x)) := by rw [A.slice_back a ha]; exact hq
  have h := hq''.comp (f x) (A.smooth_slice a (A.e a x).2 ha)
  rw [A.read_horizontal a ha hq, dr_comp_at e h hk d, dr_model]
  refine Eq.trans ?_ (partial_at hR d)
  change fderiv ℝ (fun u => q ((A.e a).symm (k u,(A.e a x).2))) t d =
    fderiv ℝ (fun u => q ((A.e a).symm
      (k u,(chartAt V i).symm (chartAt V i (A.e a x).2)))) t d
  rw [(chartAt V i).left_inv hi]

/-- Holomorphicity of the fiber transition follows from compatibility
with the same vertical complex structure on X. -/
theorem transition_holomorphic [IsScalarTower ℝ ℂ V]
    (b a : ι) (j i : Y) {s : S} {z : V} (hb : s ∈ A.U b) (ha : s ∈ A.U a)
    (hz : z ∈ (chartAt V i).target)
    (hy : A.transition b a s ((chartAt V i).symm z) ∈ (chartAt V j).source) :
    DifferentiableAt ℂ (A.changeIn b a j i s) z := by
  let r := fiberPoint V (A.e a) i s
  let q := fiberCoordinate V (A.e b) j
  have hx : f (r z) ∈ A.U b := by
    change f (A.slice a ((chartAt V i).symm z) s) ∈ A.U b
    rw [A.slice_proj a ha]
    exact hb
  have hr := A.smooth_point a i ha hz
  have hq : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,V) ∞ q (r z) := A.smooth_coord b j hx hy
  have h : ContDiffAt ℝ ∞ (A.changeIn b a j i s) z :=
    contMDiffAt_iff_contDiffAt.mp (hq.comp z hr)
  apply hol_of_real (h.differentiableAt (by simp))
  intro w
  have he (v : V) : fderiv ℝ (A.changeIn b a j i s) z v =
      dr (B × V) V q (r z) (dr V (B × V) r z v) := by
    rw [← dr_model]
    exact dr_comp hq hr v
  obtain ⟨k,hk,hJ⟩ := A.from_complex a i s z ha hz w
  rw [he (Complex.I • w), he w, hJ, hk]
  exact A.to_complex b j (r z) hx hy k

end Atlas
end ComplexFiberBundle.Geometry.HolomorphicConnections.ProductCoordinates
end
