import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyInFrames
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilySard

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A section in the real atlas with complex linear differential
for the direct sum of the parameter and the moving principal structure. -/
def SectionAt (A : Atlas P E S G ι) (u : Coord n → FixedTensor ι E Z)
    (σ : ℂ × Coord n → P) (x : ℂ × Coord n) : Prop :=
  ContinuousAt σ x ∧ ∀ i, σ x ∈ (A.c i).source →
    ContDiffAt ℝ ∞ (A.c i ∘ σ) x ∧
    ∀ v, fderiv ℝ (A.c i ∘ σ) x (Complex.I • v) =
      (u x.2).J i (A.c i (σ x)) (fderiv ℝ (A.c i ∘ σ) x v)

def coeff (A : Atlas P E S G ι) (u : Coord n → FixedTensor ι E Z)
    (i : ι) (σ : ℂ × Coord n → P) (x : ℂ × Coord n) : Z :=
  (u x.2).Φ i (A.c i (σ x)) (fderiv ℝ (A.c i ∘ σ) x (1,0))

variable {A : Atlas P E S G ι} {u : Coord n → FixedTensor ι E Z}
    {σ : ℂ × Coord n → P} {x : ℂ × Coord n}

omit [Group G] [TopologicalSpace G] in
theorem SectionAt.precomp (h : SectionAt A u σ x) {p : ℂ × Coord n}
    (k : ℂ × Coord n → ℂ) (hk : ∀ᶠ y in 𝓝 p, DifferentiableAt ℂ k y)
    (hs : ContDiffAt ℝ ∞ k p) (he : (k p,p.2) = x) :
    SectionAt A u (fun z => σ (k z,z.2)) p := by
  let r : ℂ × Coord n → ℂ × Coord n := fun z => (k z,z.2)
  have dr : DifferentiableAt ℂ r p := hk.self_of_nhds.prodMk differentiableAt_snd
  change r p = x at he
  subst x
  refine ⟨h.1.comp dr.continuousAt,?_⟩
  intro i hi
  obtain ⟨hc,H⟩ := h.2 i hi
  change ContDiffAt ℝ ∞ ((A.c i ∘ σ) ∘ r) p ∧ ∀ v,
    fderiv ℝ ((A.c i ∘ σ) ∘ r) p (Complex.I • v) =
      (u p.2).J i (A.c i (σ (r p))) (fderiv ℝ ((A.c i ∘ σ) ∘ r) p v)
  have ha : ContDiffAt ℝ ∞ r p := hs.prodMk contDiffAt_snd
  refine ⟨hc.comp p ha,?_⟩
  intro v
  rw [fderiv_comp p (hc.differentiableAt (by simp)) (dr.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (dr.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℝ (A.c i ∘ σ) (r p) (fderiv ℂ r p (Complex.I • v)) = _
  rw [map_smul]
  exact H _

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
