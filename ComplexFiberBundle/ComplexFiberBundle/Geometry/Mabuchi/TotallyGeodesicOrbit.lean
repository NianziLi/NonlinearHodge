import ComplexFiberBundle.Geometry.Mabuchi.AmbientStationarity

/-!
Proposition 5.27. Identify the orbit as a submanifold using smooth plots
of the actual Kähler form coefficients. Compare Levi-Civita accelerations
on this orbit and in the full potential space. Finally compare critical
points of the two equivariant energies, using local Killing variations in
one direction and integration of the full first variation in the other.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E}
    [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {μ : Measure S} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {d : ℕ} {B : MetricAtlas d μ}
    {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]



/-- Written in scalar form, the Koszul formula gives
m(∇ₜV,W) = (m(V,W))' − W(m(U,U))/2 − m(U,[U,W]).
The frame is pulled back by the inverse flow in FrameBracket. -/
lemma frameAcceleration_formula (K : Subgroup G) (R : P.RealForm K)
    (m : G ⧸ K → P.lie K →ₗ[ℝ] P.lie K →ₗ[ℝ] ℝ)
    (p : ℝ → G ⧸ K) (V : ℝ → P.lie K) (s : ℝ) (a : G) (X : E) (b : P.lie K) :
    FrameAcceleration R m p V s a X b ↔
    p s = project K a ∧ V s = dProject R a X ∧
    ∀ Z : E, ∃ r : ℝ,
      FrameBracket R a X Z ∧
      HasDerivAt (fun u : ℝ =>
        let q := left a (project K (P.e.symm (u • Z)))
        m q (movingField R a X q) (movingField R a X q)) r 0 ∧
      HasDerivAt (fun u : ℝ =>
        m (p (s + u)) (V (s + u)) (movingField R a Z (p (s + u))))
        (m (p s) b (movingField R a Z (p s)) +
          (r / 2 + m (p s) (V s)
            (dLeft R a (project K 1) (KillingAtOrigin.bracketAtOrigin R X Z)))) 0 := Iff.rfl

/-- Smoothness of the fiberwise metric tested on each lifted chart
before making any choice of a reduction. -/
def SmoothForms (C : SheetCover B Γ U) (k : U → Forms n Y) : Prop :=
  ∀ i a z, z ∈ (B.c i).target → ∀ (c : Patch n Y) y, y ∈ c.dom → ∀ u v,
    ContDiffAt ℝ ∞ (fun w : Rn d × Coord n => k ((a:Γ) • C.lift i w.1) c w.2 u v) (z,y)

variable {A : HolAction P n Y} {Ω : Forms n Y} {R : P.RealForm (A.stabilizer Ω)}

omit [T2Space S] [BorelSpace S] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
lemma reduction_smooth_iff (h : Kahler Ω) (R : P.RealForm (A.stabilizer Ω))
    (C : SheetCover B Γ U) (f : U → G ⧸ A.stabilizer Ω) :
    SmoothReduction C P f ↔ SmoothForms C (formOrbit A Ω ∘ f) := by
  unfold SmoothReduction SmoothForms
  simp only [fun i a z => OrbitCharts.plotAt_iff_joint A h R
    (fun y => f ((a : Γ) • C.lift i y)) z, Function.comp_apply]

/-- The metric itself can be the input. Orbit membership, joint
smoothness and deck equivariance recover a smooth equivariant reduction. -/
theorem metric_iff (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    (C : SheetCover B Γ U) (ρ : Γ →* G) (k : U → Forms n Y) :
    (∃ f : U → G ⧸ A.stabilizer Ω, k = formOrbit A Ω ∘ f ∧ SmoothReduction C P f ∧
      (∀ (a : Γ) x, f (a • x) = left (ρ a) (f x)) ∧ IntrinsicCritical C ρ R I.m f) ↔
    SmoothForms C k ∧ (∀ x, k x ∈ Set.range (A.orbit Ω)) ∧
      (∀ (a : Γ) x, k (a • x) = A.orbit (k x) (ρ a)) ∧ MabuchiCritical C ρ A Ω k := by
  constructor
  · rintro ⟨f,rfl,hf,ef,hc⟩
    exact ⟨(reduction_smooth_iff h R C f).mp hf,fun x => ⟨rep (f x),rfl⟩,
      (equivariance I ρ f).mp ef,(critical_iff h M I hf ef).mp hc⟩
  · rintro ⟨hk,hr,ek,hc⟩
    rw [← orbit_range] at hr
    choose f hf using hr
    have he : k = formOrbit A Ω ∘ f := funext fun x => (hf x).symm
    rw [he] at hk ek hc
    have sf := (reduction_smooth_iff h R C f).mpr hk
    have ef := (equivariance I ρ f).mpr ek
    exact ⟨f,he,sf,ef,(critical_iff h M I sf ef).mpr hc⟩

theorem totallyGeodesicOrbit (A : HolAction P n Y) (Ω : Forms n Y) (h : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (M : MomentMap A Ω) :
    (∀ (k : ℕ) (p : Rn k → G ⧸ A.stabilizer Ω) x,
      P.PlotAt p x ↔ ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ u v,
        ContDiffAt ℝ ∞ (fun a : Rn k × Coord n => formOrbit A Ω (p a.1) c a.2 u v) (x,z)) ∧
    IsMabuchiConnection Ω gradientAction ∧
    Function.Injective (formOrbit A Ω) ∧
    Set.range (formOrbit A Ω) = Set.range (A.orbit Ω) ∧
    Nonempty P.Exponential ∧
    ∃ I : Induced A Ω R,
      (∀ q, PotentialClass Ω (formOrbit A Ω q)) ∧
      (∀ g v, ∃! ξ : P.lie (A.stabilizer Ω),
        dProject R g (P.axisMap (A.stabilizer Ω) ξ) = v) ∧
      (∀ (L : P.Exponential) (g : G) (ξ : P.lie (A.stabilizer Ω)),
        let σ := cartanPath (A.stabilizer Ω) L g (P.axisMap (A.stabilizer Ω) ξ)
        σ 0 = project (A.stabilizer Ω) g ∧
        QuotientVelocity R σ (dProject R g (P.axisMap (A.stabilizer Ω) ξ)) ∧
        IsAffineGeodesic R I.m σ ∧ ∃ u, ParallelVelocity (formOrbit A Ω ∘ σ) u) ∧
      (∀ p : ℝ → G ⧸ A.stabilizer Ω, P.PlotAt p 0 →
        (OrbitAcceleration R I.m p 0 ↔ AmbientAcceleration (formOrbit A Ω ∘ p) 0) ∧
        (∃! b, OrbitAcceleration R I.m p b) ∧
        (∀ V : ℝ → P.lie (A.stabilizer Ω),
          (∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (V s)) →
          ∀ b, (∃ a X, FrameAcceleration R I.m p V 0 a X b) ↔ OrbitAcceleration R I.m p b) ∧
        ∀ b, OrbitAcceleration R I.m p b →
          ∀ w, AmbientAcceleration (formOrbit A Ω ∘ p) w ↔ w = I.D (p 0) b) ∧
      (∀ (C : SheetCover B Γ U) (ρ : Γ →* G) (f : U → G ⧸ A.stabilizer Ω),
        SmoothReduction C P f →
        (IntrinsicEquation C R I.m f ↔ MabuchiEquation C (formOrbit A Ω ∘ f)) ∧
        (((∀ (a : Γ) (x : U), f (a • x) = left (ρ a) (f x)) ∧
          IntrinsicCritical C ρ R I.m f) ↔
          (∀ x, formOrbit A Ω (f x) ∈ Set.range (A.orbit Ω)) ∧
          (∀ (a : Γ) (x : U), formOrbit A Ω (f (a • x)) =
            A.orbit (formOrbit A Ω (f x)) (ρ a)) ∧
          MabuchiCritical C ρ A Ω (formOrbit A Ω ∘ f))) ∧
      ∀ (C : SheetCover B Γ U) (ρ : Γ →* G) (k : U → Forms n Y),
        ((∃ f : U → G ⧸ A.stabilizer Ω, k = formOrbit A Ω ∘ f ∧ SmoothReduction C P f ∧
          (∀ (a : Γ) x, f (a • x) = left (ρ a) (f x)) ∧ IntrinsicCritical C ρ R I.m f) ↔
          SmoothForms C k ∧ (∀ x, k x ∈ Set.range (A.orbit Ω)) ∧
            (∀ (a : Γ) x, k (a • x) = A.orbit (k x) (ρ a)) ∧ MabuchiCritical C ρ A Ω k) := by
  obtain ⟨I⟩ := induced_exists h R M
  refine ⟨fun _ p x => OrbitCharts.plotAt_iff_joint A h R p x,gradientIsMabuchi Ω,
    injective_orbit A Ω,orbit_range A Ω,exponential_nonempty P,I,I.inClass,?_,?_,?_,?_,metric_iff h M I⟩
  · intro g v
    obtain ⟨ξ,hξ⟩ := (axis_bijective R g).2 v
    exact ⟨ξ,hξ,fun ζ hζ => (axis_bijective R g).1 (hζ.trans hξ.symm)⟩
  · intro L g ξ
    have ht := path_initial R L g (P.axisMap (A.stabilizer Ω) ξ)
    exact ⟨ht.1,ht.2,translated_geodesics h M I L g ξ⟩
  · intro p hp
    obtain ⟨b,hb⟩ := existence h I hp
    refine ⟨zero_iff h M I hp,⟨b,hb,fun b' hb' => orbit_unique h M I hb' hb⟩,
      fun _ hV => all_frames_iff h M I hp hV,?_⟩
    intro a ha w
    have hw := identify_accelerations h M I ha
    exact ⟨fun ht => ht.unique (I.inClass (p 0)).2.1 hw,fun he => he.symm ▸ hw⟩
  · intro C ρ f hf
    refine ⟨equation_iff h M I hf,?_,?_⟩
    · rintro ⟨ef,hf'⟩
      exact ⟨fun x => ⟨rep (f x),rfl⟩,(equivariance I ρ f).mp ef,
        (critical_iff h M I hf ef).mp hf'⟩
    · rintro ⟨_,eqv,hg⟩
      have ef := (equivariance I ρ f).mpr eqv
      exact ⟨ef,(critical_iff h M I hf ef).mpr hg⟩

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
