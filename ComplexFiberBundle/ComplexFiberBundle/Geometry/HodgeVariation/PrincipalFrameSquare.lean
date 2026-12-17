import ComplexFiberBundle.Geometry.HodgeVariation.FrameGermGauge
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalVerticalTangent

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
set_option maxHeartbeats 2400000

omit [Group G] [TopologicalSpace G] in
theorem translated_point {i : ι} {p : P} (hi : p ∈ (A.c i).source) (g : G) :
    A.R g p ∈ (A.c (A.tr i g)).source ∧ A.c (A.tr i g) (A.R g p) = A.c i p := by
  have ht := (A.c i).map_source hi
  have ht' : A.c i p ∈ (A.c (A.tr i g)).target := (A.tr_target i g).symm ▸ ht
  have he := A.tr_inv i g (A.c i p) ht
  rw [(A.c i).left_inv hi] at he
  rw [← he]
  exact ⟨(A.c (A.tr i g)).map_target ht', (A.c (A.tr i g)).right_inv ht'⟩

theorem FrameGerm.adjoint (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hu : fixedPair A H e F u)
    (hs : FrameGerm A d u σ z a) (ht : FrameGerm A d u τ z b)
    {g : G} (he : A.R g (σ z) = τ z) :
    b = adjointAt H e g⁻¹ a := by
  obtain ⟨i,hi⟩ := A.cover (σ z)
  let j := A.tr i g
  let ρ := A.R g ∘ σ
  obtain ⟨hj,hx⟩ := translated_point hi g
  have hj' : τ z ∈ (A.c j).source := he ▸ hj
  obtain ⟨ds,es⟩ := hs.1.2.2.2 i hi
  obtain ⟨dt,et⟩ := ht.1.2.2.2 j hj'
  have htρ : A.c j ∘ ρ =ᶠ[𝓝 z] A.c i ∘ σ := by
    filter_upwards [hs.1.2.2.1.eventually ((A.c i).open_source.mem_nhds hi)] with y hy
    exact (translated_point hy g).2
  have dρ : DifferentiableAt ℝ (A.c j ∘ ρ) z := ds.congr_of_eventuallyEq htρ
  have cρ : ContinuousAt ρ z := (A.cR g).continuousAt.comp hs.1.2.2.1
  have hp : A.π ∘ τ =ᶠ[𝓝 z] A.π ∘ ρ := by
    filter_upwards [ht.2,hs.2] with y hτ hσ
    exact (hτ.trans hσ.symm).trans ((A.fibers (σ y) (ρ y)).mpr ⟨g,rfl⟩)
  obtain ⟨w,hw⟩ := lift_difference_vertical pr hc (show τ z = ρ z from he.symm) hj'
    ht.1.2.2.1 cρ dt dρ hp 1
  have hjt := (A.c j).map_source hj'
  have hzero : u.Φ j (A.c j (τ z)) (infinitesimal A H e j (τ z) w) = 0 := by
    have hz := (hu.2.2 0 (Set.mem_univ _) j _ hjt).1 w
    rw [(A.c j).left_inv hj'] at hz
    exact hz
  rw [← hw,map_sub] at hzero
  have hφ := sub_eq_zero.mp hzero
  have hx' : A.c j (τ z) = A.c i (σ z) := he ▸ hx
  have h1 : u.Φ j (A.c j (τ z)) (fderiv ℝ (A.c j ∘ τ) z 1) = b :=
    (et 1).2.trans (one_smul ℂ b)
  rw [h1,htρ.fderiv_eq,hx'] at hφ
  have h2 : u.Φ i (A.c i (σ z)) (fderiv ℝ (A.c i ∘ σ) z 1) = a :=
    (es 1).2.trans (one_smul ℂ a)
  exact hφ.trans (((hu.2.2 0 (Set.mem_univ _) i _ ((A.c i).map_source hi)).2 g _).trans
    (congrArg (adjointAt H e g⁻¹) h2))

variable [IsTopologicalGroup G]

theorem FrameGerm.square (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (hu : fixedPair A H e F u)
    (hs : FrameGerm A d u σ z a) (ht : FrameGerm A d u τ z b) :
    hc.chartKilling b b = hc.chartKilling a a := by
  obtain ⟨g,hg⟩ := (A.fibers _ _).mp (hs.1.2.1.trans ht.1.2.1.symm)
  rw [hs.adjoint pr hc hu ht hg,hc.adjoint_killing]

theorem classValues_singleton (pr : Principal A D H) (hc : ComplexSemisimple H e)
    (w : Subtype (stablePair A c H e F)) {k : κ}
    (hs : FrameGerm A (c k) w.val σ z a) :
    classValues hc k z (Quot.mk _ w : stableClasses A c H e F) =
      {hc.chartKilling a a} := by
  ext x
  change x ∈ squareValues hc A (c k) z w.val ↔ x = _
  constructor
  · rintro ⟨τ,b,ht,rfl⟩
    exact hs.square pr hc w.property.1 ht
  · rintro rfl
    exact ⟨σ,a,hs,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
