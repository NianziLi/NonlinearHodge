import ComplexFiberBundle.Geometry.HodgeVariation.RawPrincipalForms

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B F E Z : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {P S G ι : Type*} [TopologicalSpace P] [TopologicalSpace S]
    {A : Atlas P E S G ι} {U : Set B}


variable [Group G] [TopologicalSpace G] {η κ : Type*} {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ} {m : ℕ} {V : Set (Fin m → ℂ)}
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ Z]

/-- The chart construction is independent of choices. It recovers the
complex structure by conjugating multiplication by i in every chart and
recovers the relative form by pullback on the vertical tangent bundle. -/
theorem principalTensors (R : Coordinates A V F Z)
    (hl : PrincipalLaw R H e) (hg : ComplexSemisimple H e) (pr : Principal A D H) :
    HolomorphicPair A F V R.K R.J R.Φ ∧
    HolomorphicAction F A H V R.K R.J R.Φ ∧ PrincipalHiggs A H e V R.Φ ∧
    ∀ i, ∀ C ∈ R.charts i, ∀ p ∈ C.c.source,
      (∀ w, fderiv ℝ C.c p (total R.K R.J i p w) = Complex.I • fderiv ℝ C.c p w) ∧
      ∀ v, R.Φ i p v = C.a (C.c p) ((fderiv ℝ C.c p (0,v)).2) := by
  refine ⟨Coordinates.holomorphic hl,Coordinates.action hl,Coordinates.basic hg pr hl,?_⟩
  intro i C hi p hp
  exact ⟨fun w => by rw [R.total_value hi hp]; exact C.coord_I _ hp w,
    fun v => DFunLike.congr_fun (R.values hi hp).2.2 v⟩

variable [FiniteDimensional ℝ E] [T2Space P] [SecondCountableTopology P]
    [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G]

/-- Starting from submersion charts with their holomorphic action and
relative form, the Cauchy-Riemann defect of the constructed tensors is
an actual gauge orbit derivative, with its flow on the full bundle. -/
theorem principalDerivativeFromCharts (R : Coordinates A V F Z)
    (hl : PrincipalLaw R H e) (surface : Oriented D) (hg : ComplexSemisimple H e)
    (pr : Principal A D H) {b : Fin m → ℂ} (hb : b ∈ V) (v : Fin m → ℂ) :
    HolomorphicPair A F V R.K R.J R.Φ ∧
    HolomorphicAction F A H V R.K R.J R.Φ ∧ PrincipalHiggs A H e V R.Φ ∧
    ∃ r ψ φ, BundleFlow A (orbitField R.K b v) r ψ φ ∧ SmoothIsotopy D r φ ∧
      ∀ p : P, ∃ i, p ∈ (A.c i).source ∧
        total R.K R.J i (b,A.c i p) (v,0) = (Complex.I • v,orbitField R.K b v i (A.c i p)) ∧
        ∀ u, HasDerivAt (pullPair (R.J i) (R.Φ i) b (A.c i p) (inChart A ψ i) u)
          (-defect (R.J i) (R.Φ i) b (A.c i p) v u) 0 := by
  obtain ⟨hp,ha,hh,_⟩ := principalTensors R hl hg pr
  exact ⟨hp,ha,hh,principalHiggsFamilyOrbitDerivative surface hg pr hp ha hh hb v⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
