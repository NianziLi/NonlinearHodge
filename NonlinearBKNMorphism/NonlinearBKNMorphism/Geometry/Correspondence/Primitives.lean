import NonlinearBKNMorphism.Analysis.Integration.Balanced
import NonlinearBKNMorphism.Geometry.Correspondence.FiberIntegral

/-!
# Pullback and transgressed primitives

To apply balanced integration it suffices to identify the values of a
one-form along straight lines in each coordinate patch. We differentiate
these identities in Lean, before antisymmetrizing and tracing.
-/

noncomputable section
namespace NonlinearBKNMorphism

open MeasureTheory Bochner Coupling Transgression
open scoped Manifold Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    {μ : Measure S} {ν : Measure B} {n : ℕ} {A : VolumeAtlas μ ν} {g : Balanced A n}

namespace Bochner.Primitive

variable (a : Primitive g)

/-- Along a line in a chart the second argument of the one-form
is extended as a constant vector field. -/
def line (i : Fin A.count) (s : S) (v w : B) (t : ℝ) : ℝ :=
  a.α i ((A.patch i).chart s + t • v) w

theorem line_derivative (i : Fin A.count) (s : S) (hs : s ∈ (A.patch i).chart.source)
    (v w : B) : HasDerivAt (a.line i s v w) (a.coeffD i s v w) 0 := by
  let y := (A.patch i).chart s
  let f : ℝ → B := fun t => y + t • v
  have hy : f 0 = y := by simp [f]
  have lineD : HasDerivAt f v 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have hc : HasFDerivAt (a.α i) (a.coeffD i s) y :=
    ((a.smooth i _ ((A.patch i).chart.map_source hs)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← hy] at hc
  have hα : HasDerivAt (fun t => a.α i (f t)) (a.coeffD i s v) 0 :=
    hc.comp_hasDerivAt 0 lineD
  have hd := hα.clm_apply (hasDerivAt_const (0 : ℝ) w)
  rw [map_zero, add_zero] at hd
  exact hd

end Bochner.Primitive

/-- A Hamiltonian evaluated on a moving section in a parallel coordinate
system. The two partial derivatives are the Hamiltonian condition and
the horizontal comoment condition respectively. -/
structure HamiltonianPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v K : E) (m : ℝ) (f : ℝ → ℝ) where
  path : ℝ → E
  speed : HasDerivAt path v 0
  h : ℝ × E → ℝ
  L : ℝ × E →L[ℝ] ℝ
  diff : HasFDerivAt h L (0, path 0)
  vertical : ∀ w, L (0,w) = -symp K w
  parallel : L (1,0) = m
  value : f =ᶠ[𝓝 (0 : ℝ)] fun t => h (t,path t)

theorem HamiltonianPath.derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v K : E} {m : ℝ} {f : ℝ → ℝ} (p : HamiltonianPath v K m f) :
    HasDerivAt f (symp v K + m) 0 := by
  have e := p.diff.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk p.speed)
  have hp : p.L (1,v) = symp v K + m := by
    rw [show ((1,v) : ℝ × E) = (0,v) + (1,0) by simp, map_add, p.vertical, p.parallel,
      symp_skew, neg_neg]
  rw [hp] at e
  exact e.congr_of_eventuallyEq p.value

section Section
variable {E L : S → Type*}
    [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    (C : (s : S) → Fin n → Components (E s)) (d : (s : S) → Fin n → Direction (E s) (L s))

/-- The two coordinate restrictions of the pulled back one-form α. -/
structure RealizesAlpha (a : Primitive g) where
  x : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
    HamiltonianPath ((C s r).p + (C s r).q) ((d s r).ev (d s r).ky)
      ((d s r).μ ⁅(d s r).A + (d s r).B, (d s r).ky⁆)
       (a.line i s (g.v i s r) (g.w i s r))
  y : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
    HamiltonianPath (Complex.I • ((C s r).p - (C s r).q)) ((d s r).ev (d s r).kx)
      ((d s r).μ ⁅Complex.I • ((d s r).A - (d s r).B), (d s r).kx⁆)
       (a.line i s (g.w i s r) (g.v i s r))

theorem alpha_localized (a : Primitive g) (h : RealizesAlpha C d a) :
    LocalizedDifferential μ ν (Frame.divergence C d) := by
  apply a.localized
  intro i s hs
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg₂ (· - ·)
    ((h.x i s hs r).derivative.unique (a.line_derivative i s hs _ _))
    ((h.y i s hs r).derivative.unique (a.line_derivative i s hs _ _))

end Section

namespace Transgression
variable {U X : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [MeasurableSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    {C : (x : X) → Fin n → Components (E x)} {e : (x : X) → E x ≃ₗᵢ[ℂ] U}
    {π : X → S} {σ : (s : S) → Measure {x // π x = s}} {k : ℕ}
    (P : ∀ s i, VariationPair k (σ s) (inFrame C e π s i))

/-- The two measured variations compute the same transgressed one-form
in all patches. Only its values, before taking derivatives, occur here. -/
structure RealizesBeta (a : Primitive g) : Prop where
  x : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
    (P s r).P.beta (σ s) =ᶠ[𝓝 (0 : ℝ)] a.line i s (g.v i s r) (g.w i s r)
  y : ∀ i s, s ∈ (A.patch i).chart.source → ∀ r,
    (P s r).Q.beta (σ s) =ᶠ[𝓝 (0 : ℝ)] a.line i s (g.w i s r) (g.v i s r)

theorem beta_localized (a : Primitive g) (h : RealizesBeta P a) :
    LocalizedDifferential μ ν (betaTrace C e π σ P) := by
  apply a.localized
  intro i s hs
  refine Finset.sum_congr rfl fun r _ => ?_
  exact congrArg₂ (· - ·)
    (((a.line_derivative i s hs _ _).congr_of_eventuallyEq (h.x i s hs r)).deriv)
    (((a.line_derivative i s hs _ _).congr_of_eventuallyEq (h.y i s hs r)).deriv)

end Transgression
end NonlinearBKNMorphism
