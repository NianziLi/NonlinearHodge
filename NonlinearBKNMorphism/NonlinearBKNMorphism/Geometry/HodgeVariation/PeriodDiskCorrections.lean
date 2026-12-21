import NonlinearBKNMorphism.Geometry.HodgeVariation.HarmonicPeriodPotentials
import NonlinearBKNMorphism.Geometry.HodgeVariation.AffineHarmonicReplacements
import NonlinearBKNMorphism.Geometry.HodgeVariation.LocalPoissonReplacement

open Filter Topology NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped ContinuousMap

noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
namespace PeriodDisk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [T2Space X] {x : X}

def AnalyticChart (a : UnitChart X) : Prop :=
  ∀ y ∈ a.inside, AnalyticAt ℂ (a.e ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)

/-- Change to a chart centred at the point when representing the real
part of a holomorphic function furnished by Poisson extension. -/
theorem localRealPart {a : UnitChart X} (ha : AnalyticChart a)
    (v : C(X,ℝ)) {y : X} (hy : y ∈ a.inside) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ y y) ∧
      ∀ᶠ z in 𝓝 y, a.R v z = (f (chartAt ℂ y z)).re := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := a.poissonReplacement
  obtain ⟨F,hF,he⟩ := h v
  let e := chartAt ℂ y
  have hm : y ∈ e.source := mem_chart_source ℂ y
  have hF' : AnalyticAt ℂ F ((a.e ∘ e.symm) (e y)) := by
    simp only [Function.comp_apply,e.left_inv hm]
    exact hF _ hy.2
  refine ⟨F ∘ (a.e ∘ e.symm),hF'.comp (ha y hy),?_⟩
  filter_upwards [a.inside_open.mem_nhds hy, e.open_source.mem_nhds hm] with z hz hs
  change a.R v z = (F (a.e (e.symm (e z)))).re
  rw [e.left_inv hs,he z hz]

omit [ChartedSpace ℂ X] [T2Space X] in
theorem linearRound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (R : ℕ → Kernel X) (b : ℕ → E →ₗ[ℝ] C(X,ℝ)) (m : ℕ) :
    ∃ A : E →ₗ[ℝ] C(X,ℝ), ∀ χ, A χ = replaceSteps R (fun i => b i χ) 0 m := by
  induction m with
  | zero => exact ⟨0,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    exact ⟨(R k).comp A + b k,fun χ => by
      simp only [LinearMap.add_apply,LinearMap.comp_apply,hA,replaceSteps]⟩

/-- On a disk the translated replacement is the real part of a
holomorphic function minus the common potential germ. -/
theorem translatedRealPart {a : UnitChart X} (ha : AnalyticChart a)
    (v u : C(X,ℝ)) {y : X} (hy : y ∈ a.inside) (V : X → ℝ)
    (hu : ∀ᶠ z in 𝓝 y, V z - V y = u z - u y) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ y y) ∧
      ∀ᶠ z in 𝓝 y, V z + (a.R v + (a.R u - u)) z = (f (chartAt ℂ y z)).re := by
  obtain ⟨f,hf,he⟩ := localRealPart ha (v + u) hy
  refine ⟨fun z => f z + ((V y - u y : ℝ) : ℂ),hf.add analyticAt_const,?_⟩
  filter_upwards [hu,he] with z hz h
  rw [map_add,ContinuousMap.add_apply] at h
  rw [Complex.add_re,Complex.ofReal_re,← h,ContinuousMap.add_apply,ContinuousMap.sub_apply]
  linarith

/-- Once local periods are carried by continuous representatives on the
coordinate disks, the translated Poisson operators supply a single real
linear obstruction and all the required harmonic corrections in its kernel. -/
theorem harmonicCorrections [CompactSpace X] [ConnectedSpace X] {n : ℕ}
    (a : ℕ → UnitChart X)
    (han : ∀ i ≤ n, AnalyticChart (a i))
    (hcover : ∀ y, ∃ i ≤ n, y ∈ (a i).inside)
    (hprivate : ∃ y i, ∀ j ≤ n, y ∈ (a j).inside → j = i)
    (hoverlap : ∀ k < n, ∃ i ≤ k, ∃ y ∈ (a i).inside, y ∈ frontier (a (k+1)).inside)
    (H : ℕ → ↥(realPeriodSpace x) →ₗ[ℝ] C(X,ℝ))
    (hH : ∀ χ, ∃ V : X → X → ℝ, CarriesRealPeriod V χ.val ∧
      ∀ i ≤ n, ∀ y ∈ (a i).inside, ∀ᶠ z in 𝓝 y, V y z - V y y = H i χ z - H i χ y) :
    ∃ d : ↥(realPeriodSpace x) →ₗ[ℝ] ℝ,
      ∀ χ, d χ = 0 → ∃ V : X → X → ℝ, CarriesRealPeriod V χ.val ∧
        ∃ u : C(X,ℝ), LocallyHarmonic (fun y z => V y z + u z) := by
  let D := fun i => (a i).inside
  let R := fun i => (a i).R
  let b := fun i => (R i).comp (H i) - H i
  obtain ⟨w,hw,hD,hstart⟩ := (a 0).harnackWeight
  obtain ⟨S,δ,sol⟩ := simultaneousReplacements D R (a 0).avg (a 0).avgOne (a 0).avgNonneg
    w hw hD hstart hcover hprivate hoverlap (fun i _ => (a i).R_one)
    (fun i _ => (a i).R_monotone) (fun i _ _ hy v => (a i).R_outside v hy)
    (fun i _ v hv _ hy h _ hz => (a i).R_pos v hv hy h hz)
  obtain ⟨A,hA⟩ := linearRound R b (n+1)
  refine ⟨δ.comp A,?_⟩
  intro χ hχ
  obtain ⟨V,hV,hinc⟩ := hH χ
  let B := fun i => b i χ
  have hu (i) (hi : i ≤ n) (y) (hy : y ∈ D i) (v : C(X,ℝ)) :
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f (chartAt ℂ y y) ∧
        ∀ᶠ z in 𝓝 y, V y z + (R i v + B i) z = (f (chartAt ℂ y z)).re :=
    translatedRealPart (han i hi) v (H i χ) hy (V y) (hinc i hi y hy)
  have hsupp : ∀ i ≤ n, ∀ y ∉ D i, B i y = 0 := by
    intro i _ y hy
    change (a i).R (H i χ) y - H i χ y = 0
    rw [(a i).R_outside _ hy,sub_self]
  have hsol := sol B hsupp
  have fixed : ∀ i ≤ n, R i (S (A χ)) + B i = S (A χ) := by
    change δ (A χ) = 0 at hχ
    rw [hA] at hχ ⊢
    refine hsol ?_ hχ
    intro i hi j hj y hy hy' v u
    obtain ⟨f,hf,he⟩ := hu i hi y hy v
    obtain ⟨g,hg,he'⟩ := hu j hj y hy' u
    refine ⟨fun z => f z - g z,hf.sub hg,?_⟩
    filter_upwards [he,he'] with z hz hz'
    rw [Complex.sub_re,← hz,← hz',add_sub_add_left_eq_sub]
  refine ⟨V,hV,S (A χ),?_⟩
  intro y
  obtain ⟨i,hi,hy⟩ := hcover y
  have e := hu i hi y hy (S (A χ))
  rw [fixed i hi] at e
  exact e

theorem geometricGenusOfDiskPotentials [CompactSpace X] {n g : ℕ}
    (hg : HasGenus X g) (h2 : 2 ≤ g) (h : ComplexAtlas X)
    (a : ℕ → UnitChart X)
    (han : ∀ i ≤ n, AnalyticChart (a i))
    (hcover : ∀ y, ∃ i ≤ n, y ∈ (a i).inside)
    (hprivate : ∃ y i, ∀ j ≤ n, y ∈ (a j).inside → j = i)
    (hoverlap : ∀ k < n, ∃ i ≤ k, ∃ y ∈ (a i).inside, y ∈ frontier (a (k+1)).inside)
    (H : ℕ → ↥(realPeriodSpace x) →ₗ[ℝ] C(X,ℝ))
    (hH : ∀ χ, ∃ V : X → X → ℝ, CarriesRealPeriod V χ.val ∧
      ∀ i ≤ n, ∀ y ∈ (a i).inside, ∀ᶠ z in 𝓝 y, V y z - V y y = H i χ z - H i χ y) :
    GeometricGenusAtLeastTwo X := by
  let _ : ConnectedSpace X := hg.1
  obtain ⟨d,hd⟩ := harmonicCorrections a han hcover hprivate hoverlap H hH
  apply geometricGenusOfHarmonicCorrections hg h2 h d
  intro χ hχ
  obtain ⟨V,hV,u,hu⟩ := hd χ hχ
  exact ⟨V,hV,u,hu⟩

end PeriodDisk
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking
end
