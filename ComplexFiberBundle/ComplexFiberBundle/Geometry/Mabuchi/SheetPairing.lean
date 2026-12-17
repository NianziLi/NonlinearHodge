import ComplexFiberBundle.Geometry.Mabuchi.OrbitStationarity

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y] {Ω : Forms n Y}

omit [CompactSpace Y] [ConnectedSpace Y] in
private lemma pulled_integral (f : Bihol n Y) (η : Forms n Y)
    (u : Y → ℝ) (hu : Continuous u) :
    (∫ y, u (f.e y) ∂volumeOf (pull f η)) = ∫ y, u y ∂volumeOf η := by
  calc
    _ = ∫ y, u y ∂Measure.map f.e (volumeOf (pull f η)) :=
      (integral_map f.e.continuous.measurable.aemeasurable
        hu.aestronglyMeasurable).symm
    _ = _ := by rw [volume_map]

/-- The squared speed of a germ in the full space is unchanged by
the pullback along any biholomorphism of the fibre. -/
theorem pulled_square {γ δ : ℝ → Forms n Y} (f : Bihol n Y)
    (he : δ =ᶠ[𝓝 (0:ℝ)] (fun s => pull f (γ s))) (hk : Kahler (γ 0))
    {v : Y → ℝ} (hv : AmbientSpeed γ v) : square δ = square γ := by
  have hk' : Kahler (pull f (γ 0)) := by
    refine ⟨fun c => hk.1 (move f c), ?_⟩
    intro c d z g hz hg hd he' a b
    exact hk.2 (move f c) (move f d) z g hz hg hd
      (he'.mono fun _ hxy => congrArg (fun y => f.e y) hxy) a b
  have hv' : AmbientSpeed (fun s => pull f (γ s)) (v ∘ f.e) := by
    refine ⟨⟨hv.1.1.comp f.e.continuous,fun c => hv.1.2 (move f c)⟩,?_,
      pull_potential_velocity f γ v hv.2.2⟩
    exact (pulled_integral f (γ 0) v hv.1.1).trans hv.2.1
  rw [square_congr he, square_eq hk' hv', square_eq hk hv]
  unfold potentialMetric
  rw [← VolumeComparison.volumeOf_eq_dV hk', ← VolumeComparison.volumeOf_eq_dV hk]
  exact congrArg (fun r : ℝ => r / 4)
    (pulled_integral f (γ 0) (fun y => v y * v y) (hv.1.1.mul hv.1.1))

/-- The symmetric bilinear form in local coordinates follows from
linearity of velocity representatives and the potential integral. -/
theorem chart_bilinear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : X →ₗ[ℝ] (Y → ℝ)} (hk : Kahler Ω) (hn : ∀ v, NormalAt Ω (D v)) :
    ∃ P : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, (∀ v w, P v w = potentialMetric Ω (D v) (D w)) ∧
      (∀ v w, P v w = P w v) := by
  have hi (v w : X) : Integrable (fun y => D v y * D w y) (dV Ω) :=
    continuous_integrable hk ((hn v).1.1.mul (hn w).1.1)
  let P : X →ₗ[ℝ] X →ₗ[ℝ] ℝ := by
    refine LinearMap.mk₂ ℝ (fun v w => potentialMetric Ω (D v) (D w)) ?_ ?_ ?_ ?_
    · intro u v w
      simp only [map_add,potentialMetric,Pi.add_apply,add_mul]
      exact integral_add (hi u w) (hi v w)
    · intro c u v
      simp only [map_smul,potentialMetric,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
    · intro u v w
      simp only [map_add,potentialMetric,Pi.add_apply,mul_add]
      exact integral_add (hi u v) (hi u w)
    · intro c u v
      simp only [map_smul,potentialMetric,Pi.smul_apply,smul_eq_mul,mul_left_comm (D u _),
        integral_const_mul]
  exact ⟨P, fun _ _ => rfl, fun v w => pairing_swap Ω (D v) (D w)⟩

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

theorem square_linearPath {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x v : X) : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

def sheetPlot (C : SheetCover B Γ U) (H : ℝ → U → Forms n Y) (i : S)
    (p : ℝ × Rn d) := H p.1 (C.lift i p.2)

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {G : Type*} [Group G] [TopologicalSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {P : LieChart G E}
    {A : HolAction P n Y} {C : SheetCover B Γ U}

/-- A change of sheet acts by a fixed biholomorphism on the germ of the
family. The time component of a tangent vector is unchanged. -/
theorem sheet_change {H : ℝ → U → Forms n Y} {ρ : Γ →* G}
    (he : ∀ t (a : Γ) x, H t (a • x) = A.orbit (H t x) (ρ a))
    (i j s : S) (hi : s ∈ (B.c i).source) (hj : s ∈ (B.c j).source) (t : ℝ)
    {Pj : (ℝ × Rn d) →ₗ[ℝ] (ℝ × Rn d) →ₗ[ℝ] ℝ}
    (h : ∀ (γ : ℝ → ℝ × Rn d) v, γ 0 = (t,B.c j s) → HasDerivAt γ v 0 →
      Kahler ((sheetPlot C H j ∘ γ) 0) ∧ (∃ u, AmbientSpeed (sheetPlot C H j ∘ γ) u) ∧
      square (sheetPlot C H j ∘ γ) = Pj v v) (v : ℝ × Rn d) :
    square (fun r : ℝ => sheetPlot C H i ((t,B.c i s) + r • v)) =
      Pj (v.1,fderiv ℝ (B.tr i j) (B.c i s) v.2)
        (v.1,fderiv ℝ (B.tr i j) (B.c i s) v.2) := by
  let z := B.c i s
  let l := fun r : ℝ => z + r • v.2
  let γ := fun r : ℝ => (t + r • v.1, B.tr i j (l r))
  have hl : l 0 = z := by simp [l]
  have hγ : γ 0 = (t, B.c j s) := by
    simp only [γ,hl,zero_smul,add_zero,MetricAtlas.tr,Function.comp_apply,z,(B.c i).left_inv hi]
  have hT : ContDiffAt ℝ ∞ (B.tr i j) z :=
    B.change i j z ((B.c i).map_source hi) (by
      rw [show (B.c i).symm z = s from (B.c i).left_inv hi]
      exact hj)
  have hd : HasDerivAt l v.2 0 := square_linearPath z v.2
  have hf : HasFDerivAt (B.tr i j) (fderiv ℝ (B.tr i j) z) (l 0) := by
    rw [hl]
    exact (hT.differentiableAt (by simp)).hasFDerivAt
  have hγ' : HasDerivAt γ (v.1, fderiv ℝ (B.tr i j) z v.2) 0 :=
    (square_linearPath t v.1).prodMk (hf.comp_hasDerivAt 0 hd)
  obtain ⟨hk,⟨u,hu⟩,hsq⟩ := h γ _ hγ hγ'
  obtain ⟨a,ha⟩ := C.change_lift i j s hi hj
  refine Eq.trans (pulled_square (A.back (ρ a)) ?_ hk hu) hsq
  have hl' : Tendsto l (𝓝 0) (𝓝 z) := hl ▸ hd.continuousAt.tendsto
  filter_upwards [hl'.eventually ha] with r hr
  change H (t + r • v.1) (C.lift i (l r)) =
    pull (A.back (ρ a)) (H (t + r • v.1) (C.lift j (B.tr i j (l r))))
  rw [hr,he]
  rfl

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {B : MetricAtlas d μ}
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]
  {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {G : Type*} [Group G] [TopologicalSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {P : LieChart G E}
    {A : HolAction P n Y} {C : SheetCover B Γ U}


/-- Polarization gives the transformation of the mixed components.
The time component is constant under changes of base coordinates. -/
theorem mixed_change {H : ℝ → U → Forms n Y} {ρ : Γ →* G}
    (he : ∀ t (a : Γ) x, H t (a • x) = A.orbit (H t x) (ρ a))
    (i j s : S) (hi : s ∈ (B.c i).source) (hj : s ∈ (B.c j).source) (t : ℝ)
    {Pi Pj : (ℝ × Rn d) →ₗ[ℝ] (ℝ × Rn d) →ₗ[ℝ] ℝ}
    (hiM : (∀ v w, Pi v w = Pi w v) ∧
      ∀ (γ : ℝ → ℝ × Rn d) v, γ 0 = (t,B.c i s) → HasDerivAt γ v 0 →
      Kahler ((sheetPlot C H i ∘ γ) 0) ∧ (∃ u, AmbientSpeed (sheetPlot C H i ∘ γ) u) ∧
      square (sheetPlot C H i ∘ γ) = Pi v v)
    (hjM : (∀ v w, Pj v w = Pj w v) ∧
      ∀ (γ : ℝ → ℝ × Rn d) v, γ 0 = (t,B.c j s) → HasDerivAt γ v 0 →
      Kahler ((sheetPlot C H j ∘ γ) 0) ∧ (∃ u, AmbientSpeed (sheetPlot C H j ∘ γ) u) ∧
      square (sheetPlot C H j ∘ γ) = Pj v v)
    (v : Rn d) : Pi (0,v) (1,0) = Pj (0,fderiv ℝ (B.tr i j) (B.c i s) v) (1,0) := by
  let L := fun a : ℝ × Rn d => (a.1,fderiv ℝ (B.tr i j) (B.c i s) a.2)
  have hd (a : ℝ × Rn d) : Pi a a = Pj (L a) (L a) := by
    have hr := (hiM.2 (fun r : ℝ => (t,B.c i s) + r • a) a (by simp)
      (square_linearPath (t,B.c i s) a)).2.2
    exact hr.symm.trans (sheet_change (C := C) he i j s hi hj t hjM.2 a)
  have hpair (x y : ℝ × Rn d) : Pi x y = Pj (L x) (L y) := by
    have ha : L (x + y) = L x + L y := by
      apply Prod.ext
      · rfl
      · exact map_add (fderiv ℝ (B.tr i j) (B.c i s)) x.2 y.2
    have h := hd (x+y)
    rw [ha] at h
    simp only [map_add,LinearMap.add_apply,hiM.1 y x,hjM.1 (L y) (L x),hd x,hd y] at h
    linarith
  simpa only [L,map_zero] using hpair (0,v) (1,0)

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
