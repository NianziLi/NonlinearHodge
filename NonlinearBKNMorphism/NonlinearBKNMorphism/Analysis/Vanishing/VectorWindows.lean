import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume

/-!
# Restricting preferred charts to a prescribed open cover

The coordinate functions and the inverse coordinate functions are
unchanged. This gives the same derivatives for all plots and preserves
the Hermitian condition on a two-form. The preferred chart domains may
thus be chosen small enough for independently given local bundle frames.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Filter Topology Bochner
open scoped Manifold ContDiff

/-- An open neighborhood of each point. -/
structure Windows (S : Type*) [TopologicalSpace S] where
  patch : S → Set S
  opened : ∀ p, IsOpen (patch p)
  mem : ∀ p, p ∈ patch p

namespace Windows

variable {S : Type*} [TopologicalSpace S] (U : Windows S)
    (E : Type*) [NormedAddCommGroup E] [ChartedSpace E S]

def chart (p : S) : OpenPartialHomeomorph S E :=
  (chartAt E p).restrOpen (U.patch p) (U.opened p)

theorem source (p : S) : (U.chart E p).source = (chartAt E p).source ∩ U.patch p := rfl

theorem target (p : S) :
    (U.chart E p).target = (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U.patch p := rfl

theorem forward (p : S) (q : S) : U.chart E p q = chartAt E p q := rfl

theorem backward (p : S) (x : E) : (U.chart E p).symm x = (chartAt E p).symm x := rfl

@[instance_reducible]
def charts : ChartedSpace E S where
  atlas := Set.range (U.chart E)
  chartAt := U.chart E
  mem_chart_source p := ⟨mem_chart_source E p, U.mem p⟩
  chart_mem_atlas p := ⟨p,rfl⟩

variable [NormedSpace ℂ E]

theorem transition [IsManifold 𝓘(ℂ,E) 1 S] (p q : S) :
    ContDiffOn ℂ 1 ((U.chart E p).symm.trans (U.chart E q))
      ((U.chart E p).symm.trans (U.chart E q)).source := by
  have h := (StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℂ,E))
    (chart_mem_atlas E p) (chart_mem_atlas E q)).1
  have h' : ContDiffOn ℂ 1 ((chartAt E p).symm.trans (chartAt E q))
      ((chartAt E p).symm.trans (chartAt E q)).source := by simpa [contDiffPregroupoid] using h
  exact h'.mono fun _ hx => ⟨hx.1.1,hx.2.1⟩

theorem manifold [IsManifold 𝓘(ℂ,E) 1 S] :
    letI := U.charts E
    IsManifold 𝓘(ℂ,E) 1 S := by
  have h := U.transition E
  let _ := U.charts E
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  exact (h p q).mono fun _ hx => hx.1

/-- The original form in the restricted preferred atlas. -/
def form (Ω : Subfibrations.TwoForm E S) :
    letI := U.charts E
    Subfibrations.TwoForm E S := fun p => Ω p

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem smooth_iff (f : D → S) (s : Set D) :
    let a := ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f s
    letI := U.charts E
    ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f s ↔ a := by
  simp only [ContMDiffOn,contMDiffWithinAt_iff]
  rfl

theorem mdiff_iff (f : D → S) (x : D) :
    let a := MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x
    letI := U.charts E
    MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) f x ↔ a := by
  simp only [mdifferentiableAt_iff]
  rfl

theorem deriv_same (f : D → S) (x : D) :
    let a := Coupling.Global.D D E f x
    letI := U.charts E
    Coupling.Global.D D E f x = a := by
  have hh := U.mdiff_iff E f x
  simp only [Coupling.Global.D,mfderiv]
  split <;> split
  · rfl
  · rename_i h k; exact (k (hh.mp h)).elim
  · rename_i h k; exact (h (hh.mpr k)).elim
  · rfl

theorem pull_same (Ω : Subfibrations.TwoForm E S) (f : D → S) :
    let a := Coupling.Global.plot Ω f
    let Ω₁ := U.form E Ω
    letI := U.charts E
    Coupling.Global.plot Ω₁ f = a := by
  funext x
  exact congrArg ((Ω (f x)).compContinuousLinearMap) (U.deriv_same E f x)

theorem hermitian {Ω : Subfibrations.TwoForm E S}
    (hΩ : Subfibrations.Hermitian (baseComplex E S) Ω) :
    let Ω₁ := U.form E Ω
    letI := U.charts E
    Subfibrations.Hermitian (baseComplex E S) Ω₁ := by
  refine ⟨?_,fun x v w => hΩ.2.1 x v w,?_⟩
  · intro n f s ho hf
    have h := hΩ.1 f s ho ((U.smooth_iff E f s).mp hf)
    exact Eq.mp (congrArg (fun g => ContDiffOn ℝ ∞ g s) (U.pull_same E Ω f).symm) h
  rintro ⟨x,v⟩ hv
  exact hΩ.2.2 ⟨x,v⟩ hv

end Windows

end NonlinearBKNMorphism.Vanishing.Vector
