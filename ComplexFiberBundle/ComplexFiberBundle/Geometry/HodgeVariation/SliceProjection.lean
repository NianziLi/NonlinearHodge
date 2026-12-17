import ComplexFiberBundle.Geometry.HodgeVariation.SplitEquationGraph
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitLinearProjection
import ComplexFiberBundle.Geometry.HodgeVariation.OrbitClosedRange
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G E H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- A local product with an embedded tangent space. The orbit of the
center has the specified dense set of smooth infinitesimal velocities.
Only the restriction of the chart to the slice is complex differentiable. -/
structure Immersion (O : Set E) (a : G × H → E) : Prop where
  zero : a 0 = 0
  real : ContDiffAt ℝ 1 a 0
  slice : DifferentiableAt ℂ (fun u => a (0,u)) 0
  inj : Function.Injective (fderiv ℝ a 0)
  closed : IsClosed (range (fderiv ℝ a 0))
  tangent : range (fun x : G => fderiv ℝ a 0 (x,0)) = closure O

variable {O : Set E} {a : G × H → E} (h : Immersion O a)

omit [CompleteSpace G] [CompleteSpace E] [CompleteSpace H] in
include h in
theorem Immersion.on_slice (u : H) :
    fderiv ℝ a 0 (0,Complex.I • u) = Complex.I • fderiv ℝ a 0 (0,u) := by
  let s := fun u => a (0,u)
  let i := fun u : H => ((0 : G),u)
  have di : HasFDerivAt i (ContinuousLinearMap.inr ℝ G H) 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : G) (0 : H)).prodMk (hasFDerivAt_id (0 : H))
  have de := (h.real.differentiableAt one_ne_zero).hasFDerivAt.comp (f := i) 0 di
  have hu (v : H) : fderiv ℝ a 0 (0,v) = fderiv ℂ s 0 v :=
    DFunLike.congr_fun (de.unique (h.slice.hasFDerivAt.restrictScalars ℝ)) v
  rw [hu,hu,map_smul]

omit [CompleteSpace G] [CompleteSpace E] [CompleteSpace H] in
include h in
theorem Immersion.on_orbit (ho : ∀ v ∈ O, Complex.I • v ∈ O) (x : G) :
    ∃ x' : G, fderiv ℝ a 0 (x',0) = Complex.I • fderiv ℝ a 0 (x,0) := by
  have hc : Continuous (fun y : E => Complex.I • y) := continuous_const.smul continuous_id
  have hm : closure O ⊆ (fun y : E => Complex.I • y) ⁻¹' closure O :=
    closure_minimal (fun y hy => subset_closure (ho y hy)) (isClosed_closure.preimage hc)
  change Complex.I • fderiv ℝ a 0 (x,0) ∈ range (fun t : G => fderiv ℝ a 0 (t,0))
  rw [h.tangent]
  apply hm
  rw [← h.tangent]
  exact ⟨x,rfl⟩

include h in
/-- Extend the slice coordinate to the whole Hilbert space, with a
complex derivative at the center, using only real local inversion.
No right inverse for an equation map is required. -/
theorem Immersion.projection (ho : ∀ v ∈ O, Complex.I • v ∈ O) :
    ∃ p : E → H, p 0 = 0 ∧ DifferentiableAt ℂ p 0 ∧
      (∀ᶠ x in 𝓝 0, p (a x) = x.2) ∧
      ∀ y ∈ O, fderiv ℂ p 0 y = 0 := by
  let B := fderiv ℝ a 0
  let _ := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨L,hl⟩ := left_inverse (E := E) (D := G × H) B h.inj h.closed
  obtain ⟨P,hp⟩ := complex_projection B L hl h.on_slice (h.on_orbit ho)
  let L' := ((ContinuousLinearMap.fst ℝ G H).comp L).prod (P.restrictScalars ℝ)
  have hL : L'.comp B = ContinuousLinearMap.id ℝ (G × H) := by
    apply ContinuousLinearMap.ext
    intro x
    change ((L (B x)).1,P (B x)) = x
    rw [hl x,hp x]
  have df : HasFDerivAt (L' ∘ a) (ContinuousLinearMap.id ℝ (G × H)) 0 := by
    rw [← hL]
    exact L'.hasFDerivAt.comp 0 (h.real.differentiableAt one_ne_zero).hasFDerivAt
  have sf : ContDiffAt ℝ 1 (L' ∘ a) 0 := L'.contDiff.contDiffAt.comp 0 h.real
  obtain ⟨g,hg,_,dg,hinv,_⟩ :=
    TwoLevelSlice.inverse_at_zero (by simp [h.zero]) sf df
  let p := fun y : E => (g (L' y)).2
  have dg' : HasFDerivAt g (ContinuousLinearMap.id ℝ (G × H)) (L' 0) := by
    rwa [map_zero]
  have dp : HasFDerivAt p (P.restrictScalars ℝ) 0 := (dg'.comp 0 L'.hasFDerivAt).snd
  have dp' : HasFDerivAt p P 0 := hasFDerivAt_of_restrictScalars ℝ dp rfl
  refine ⟨p,by simp [p,hg],dp'.differentiableAt,
    hinv.mono (fun x hx => congrArg Prod.snd hx),?_⟩
  intro y hy
  have hm := subset_closure hy
  rw [← h.tangent] at hm
  obtain ⟨x,rfl⟩ := hm
  rw [dp'.fderiv]
  exact hp (x,0)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
