import NonlinearBKNMorphism.Cohomology.Transgression.CompactFiber
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open MeasureTheory Filter Topology
open scoped Manifold

/-!
# Smooth families on compact fibers

A C¹ germ along the entire initial slice suffices. We first work in a
chart of the fiber, differentiate in the time direction and then use
compactness to pass from pointwise germs to a uniform time interval.
-/

noncomputable section

namespace NonlinearBKNMorphism.Transgression

variable {X V W : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem TimeC1.of_charts {f : ℝ → X → W}
    (h : ∀ x : X, ContDiffAt ℝ 1
      (fun q : ℝ × V => f q.1 ((chartAt V x).symm q.2)) (0, chartAt V x x)) :
    TimeC1 f := by
  apply TimeC1.of_germs
  intro x
  let e := chartAt V x
  let F (q : ℝ × V) := f q.1 (e.symm q.2)
  let G (p : ℝ × X) := (p.1, e p.2)
  have hc (p : ℝ × X) (hp : p.2 ∈ e.source) : ContinuousAt G p :=
    continuousAt_fst.prodMk ((e.continuousAt hp).comp continuousAt_snd)
  have hx : x ∈ e.source := mem_chart_source _ _
  have ht : ∀ᶠ p : ℝ × X in 𝓝 (0,x), p.2 ∈ e.source ∧ ContDiffAt ℝ 1 F (G p) :=
    Eventually.and (continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hx) :
      ∀ᶠ p : ℝ × X in 𝓝 (0,x), p.2 ∈ e.source)
      ((hc (0,x) hx).eventually ((h x).eventually (by norm_num)))
  have slice (p : ℝ × X) (hp : p.2 ∈ e.source) (hf : ContDiffAt ℝ 1 F (G p)) :
      HasDerivAt (fun t => f t p.2) (fderiv ℝ F (G p) (1,0)) p.1 := by
    have hd := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 (e p.2))
    have a := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt p.1 hd
    simpa only [Function.comp_def, F, e.left_inv hp] using! a
  filter_upwards [ht.eventually_nhds] with p hp
  obtain ⟨hs,hf⟩ := hp.self_of_nhds
  refine ⟨(hf.continuousAt.comp (hc p hs)).congr_of_eventuallyEq ?_,
    (((hf.continuousAt_fderiv one_ne_zero).comp (hc p hs)).clm_apply
      (continuousAt_const (y := ((1,0) : ℝ × V)))).congr_of_eventuallyEq ?_,
    (slice p hs hf).differentiableAt⟩
  · filter_upwards [hp] with q hq
    simp only [Function.comp_def, F, G, e.left_inv hq.1]
  · filter_upwards [hp] with q hq
    exact (slice q hq.1 hq.2).deriv

variable [IsManifold 𝓘(ℝ,V) 1 X]

theorem TimeC1.of_contMDiffAt {f : ℝ → X → W}
    (h : ∀ x : X, ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,W) 1
      (fun q : ℝ × X => f q.1 q.2) (0,x)) : TimeC1 f := by
  apply TimeC1.of_charts (V := V)
  intro x
  let e := chartAt V x
  let ψ (p : ℝ × V) := (p.1,e.symm p.2)
  have hx : x ∈ e.source := mem_chart_source _ _
  have hs : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) 1 e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hp : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 1 ψ (0,e x) :=
    contMDiffAt_fst.prodMk (hs.comp (0,e x) (f := Prod.snd) contMDiffAt_snd)
  have h' : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,W) 1
      (fun q : ℝ × X => f q.1 q.2) (ψ (0,e x)) := by
    simpa only [ψ, e.left_inv hx] using h x
  have hh := h'.comp _ hp
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
  exact hh.contDiffAt

/-- Restricting an ordinary C¹ Hamiltonian to a C¹ flow. -/
theorem TimeC1.of_flow {φ : ℝ → X → X} {g : X → W}
    (hφ : ∀ x : X, ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) 1
      (fun q : ℝ × X => φ q.1 q.2) (0,x))
    (hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) 1 g) :
    TimeC1 (fun t x => g (φ t x)) :=
  TimeC1.of_contMDiffAt (V := V) (fun x => (hg _).comp (0,x) (hφ x))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k : ℕ}
    {A K : X → E} {m : X → ℝ}

/-- A jointly C¹ potential, path and moving tangent vectors give
regularity of the full moving integral, including its Jacobian. -/
theorem NormalVariation.regular_of_contMDiffAt (P : NormalVariation k A K m)
    (hpath : ∀ x : X, ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) 1
      (fun p : ℝ × X => P.path p.2 p.1) (0,x))
    (hjet : ∀ i, ∀ x : X, ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) 1
      (fun p : ℝ × X => (P.jet p.2).moving i p.1) (0,x))
    (hH : ∀ x, ContMDiffAt (𝓘(ℝ,V).prod (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E))) 𝓘(ℝ,ℝ) 1
      (fun p : X × ℝ × E => P.potential p.1 p.2) (x,0,P.path x 0)) :
    P.Regular := by
  have hj (i) : TimeC1 (fun t x => (P.jet x).moving i t) :=
    TimeC1.of_contMDiffAt (hjet i)
  refine ⟨TimeC1.of_contMDiffAt (V := V) ?_,
    NormalJet.density_regular (fun i j => (hj i).symplectic (hj j)) P.regular,
    TimeC1.of_contMDiffAt (V := V) ?_⟩
  · intro x
    have a : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 1
        (fun p : ℝ × X => (p.1, P.path p.2 p.1)) (0,x) :=
      contMDiffAt_fst.prodMk (hpath x)
    exact (hH x).comp (0,x) (contMDiffAt_snd.prodMk a)
  · intro x
    have c : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 1
        (fun p : ℝ × X => ((0 : ℝ),p.2)) (0,x) :=
      contMDiffAt_const.prodMk contMDiffAt_snd
    have a : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 1
        (fun p : ℝ × X => (p.1, P.path p.2 0)) (0,x) :=
      contMDiffAt_fst.prodMk ((hpath x).comp (0,x) c)
    exact (hH x).comp (0,x) (contMDiffAt_snd.prodMk a)

end NonlinearBKNMorphism.Transgression

namespace NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Transgression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Hamiltonian equation on tangent vectors uniquely fixes the
tangential velocity. This also works when the tangent space is zero. -/
theorem velocity_eq_projection (F : Submodule ℂ E) [F.HasOrthogonalProjection]
    {u w : E} (hu : u ∈ F)
    (h : ∀ z ∈ F, symp u z = symp w z) : u = F.starProjection w := by
  let d := u - F.starProjection w
  have hd : d ∈ F := F.sub_mem hu (F.starProjection_apply_mem w)
  have hz := F.smul_mem Complex.I hd
  have ho := (Submodule.mem_orthogonal' F _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := F) w) _ hz
  rw [inner_sub_left, sub_eq_zero] at ho
  have hh : symp d (Complex.I • d) = 0 := by
    have ha := h _ hz
    unfold symp at *
    rw [ho] at ha
    rw [show d = u - F.starProjection w from rfl, inner_sub_left, Complex.sub_im,
      sub_eq_zero]
    exact ha
  rw [symp, inner_smul_right, Complex.I_mul_im, inner_self_eq_norm_sq_to_K] at hh
  change ((‖d‖ : ℂ) ^ 2).re = 0 at hh
  rw [← Complex.ofReal_pow, Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at hh
  exact sub_eq_zero.mp hh

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) 1 X]
    {F : X → Submodule ℂ E} [∀ x, (F x).HasOrthogonalProjection] {v w : X → E}
    {ν : Measure X}

/-- Construct the tangential data from a C¹ volume-preserving flow,
local immersions into the ambient chart and ambient Hamiltonians.
The second Hamiltonian controls the speed through the restricted
Hamiltonian equation. The first is the observable being integrated. -/
def RegularFlow.ofHamiltonian
    (φ : ℝ → X ≃ᵐ X) (φ₀ : ∀ x, φ 0 x = x)
    (hφ : ∀ x : X, ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) 1
      (fun q : ℝ × X => φ q.1 q.2) (0,x))
    (pres : ∀ᶠ t in 𝓝 (0 : ℝ), MeasurePreserving (φ t) ν ν)
    (ι : X → X → E) (hι : ∀ x, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) 1 (ι x) x)
    (g : X → ℝ) (H G : X → E → ℝ)
    (hg : ∀ x, ∀ᶠ y in 𝓝 x, g y = H x (ι x y))
    (hH : ∀ x, ContDiffAt ℝ 1 (H x) (ι x x))
    (dH : ∀ x z, fderiv ℝ (H x) (ι x x) z = -symp (v x) z)
    (L : X → E →L[ℝ] ℝ) (hG : ∀ x, HasFDerivAt (G x) (L x) (ι x x))
    (dG : ∀ x z, L x z = -symp (w x) z)
    (hu : ∀ x, deriv (fun t => ι x (φ t x)) 0 ∈ F x)
    (flow : ∀ x, ∀ z ∈ F x, symp (deriv (fun t => ι x (φ t x)) 0) z =
      -fderiv ℝ (G x) (ι x x) z) :
    RegularFlow ν F v w where
  φ := φ
  g := g
  path x t := ι x (φ t x)
  H := H
  pres := pres
  regular := by
    apply TimeC1.of_flow (V := V) (φ := fun t x => φ t x) hφ
    intro x
    exact ((hH x).contMDiffAt.comp x (hι x)).congr_of_eventuallyEq (hg x)
  pull := by
    intro x
    have hc : ContinuousAt (fun t => φ t x) 0 :=
      (hφ x).continuousAt.comp (f := fun t : ℝ => (t,x))
        (continuousAt_id.prodMk continuousAt_const)
    have hx : Tendsto (fun t => φ t x) (𝓝 0) (𝓝 x) := by
      simpa only [ContinuousAt, φ₀] using hc
    exact hx.eventually (hg x)
  speed := by
    intro x
    have he := velocity_eq_projection (F x) (w := w x) (hu x) (by
      intro z hz
      rw [flow x z hz, (hG x).fderiv, dG, neg_neg])
    rw [← he]
    have h₁ : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) 1 (fun t => φ t x) 0 :=
      (hφ x).comp (0 : ℝ) (f := fun t : ℝ => (t,x))
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have h₂ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) 1 (ι x) (φ 0 x) := by
      rw [φ₀]
      exact hι x
    exact ((h₂.comp 0 h₁).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
  differentiable := by
    intro x
    rw [φ₀]
    exact (hH x).differentiableAt one_ne_zero
  hamiltonian := by
    intro x z
    rw [φ₀, dH]

end NonlinearBKNMorphism.Subfibrations
