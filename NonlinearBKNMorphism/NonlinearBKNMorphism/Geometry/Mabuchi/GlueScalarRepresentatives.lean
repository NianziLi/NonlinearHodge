import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect
import NonlinearBKNMorphism.Geometry.Mabuchi.WeakLaplacianRegularity
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveAtlasApproximation

noncomputable section
open Filter MeasureTheory Metric
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]
variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

/-- A continuous local representative of a measurable function on one chart. -/
def IsScalarGerm (f : Y → ℝ) (c : Patch n Y) (x : Coord n) (g : Coord n → ℝ) : Prop :=
  ContinuousAt g x ∧ ∃ U ∈ 𝓝 x, ∀ᵐ z ∂chartLebesgue n, z ∈ U → f (c.param z) = g z

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma common_value {f : Y → ℝ} {c : Patch n Y} {x : Coord n}
    {g h : Coord n → ℝ} (hg : IsScalarGerm f c x g) (hh : IsScalarGerm f c x h) :
    g x = h x := by
  obtain ⟨cg,U,hU,hg⟩ := hg
  obtain ⟨ch,V,hV,hh⟩ := hh
  by_contra hn
  have hs : {z | z ∈ U ∧ z ∈ V ∧ g z ≠ h z} ∈ 𝓝 x :=
    inter_mem hU (inter_mem hV ((cg.prodMk_nhds ch) (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hn)))
  apply (Measure.measure_pos_of_mem_nhds (chartLebesgue n) hs).ne'
  apply measure_mono_null _ (ae_iff.mp (hg.and hh))
  intro z hz he
  exact hz.2.2 ((he.1 hz.1).symm.trans (he.2 hz.2.1))

omit [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma transport_scalar_germ
    (ht : ∀ (c d : Patch n Y) (P : Coord n → Prop),
      (∀ᵐ z ∂chartLebesgue n, z ∈ d.dom → P z) →
      ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → c.param z ∈ chartSet d → P (changeParam c d z))
    {f : Y → ℝ} {c d : Patch n Y} {x y : Coord n} (hx : x ∈ c.dom)
    (hy : y ∈ d.dom) (he : c.param x = d.param y) {g : Coord n → ℝ}
    (hg : IsScalarGerm f d y g) :
    ∃ h, IsScalarGerm f c x h ∧ h x = g y := by
  have hi : c.param x ∈ chartSet d := ⟨y,hy,he.symm⟩
  have hi' : changeParam c d x = y := by
    change reader d (c.param x) = _
    obtain ⟨r,hr⟩ := d.inverse
    have hr' := readSpec d hi
    exact (hr _ hr'.1).1.symm.trans ((congrArg r (hr'.2.1.trans he)).trans (hr y hy).1)
  have cp := (c.hol x hx).continuousAt
  have cc : ContinuousAt (changeParam c d) x :=
    (readSpec d hi).2.2.continuousAt.comp cp
  obtain ⟨cg,U,hU,hg⟩ := hg
  rw [← hi'] at cg hU
  refine ⟨g ∘ changeParam c d,⟨cg.comp cc,?_,?_,?_⟩,congrArg g hi'⟩
  · exact {z | z ∈ c.dom ∧ c.param z ∈ chartSet d ∧ changeParam c d z ∈ U}
  · exact inter_mem (c.openDom.mem_nhds hx) (inter_mem (cp (d.openImage.mem_nhds hi)) (cc hU))
  · have h := ht c d (fun z => z ∈ U → f (d.param z) = g z)
      (hg.mono fun _ hz _ => hz)
    filter_upwards [h] with z hz
    intro hez
    have hh := hz hez.1 hez.2.1 hez.2.2
    have hv : d.param (changeParam c d z) = c.param z := (readSpec d hez.2.1).2.1
    rw [hv] at hh
    exact hh

private lemma countable_ae {P : Coord n → Prop} {U : Set (Coord n)}
    (h : ∀ z ∈ U, ∃ S : Set (Coord n), IsOpen S ∧ z ∈ S ∧
      ∀ᵐ x ∂chartLebesgue n, x ∈ S → P x) :
    ∀ᵐ x ∂chartLebesgue n, x ∈ U → P x := by
  let C := {S : Set (Coord n) | IsOpen S ∧ ∀ᵐ x ∂chartLebesgue n, x ∈ S → P x}
  obtain ⟨D,hd,hsub,hunion⟩ := TopologicalSpace.isOpen_sUnion_countable C (fun _ hs => hs.1)
  let := hd.to_subtype
  have ha : ∀ᵐ x ∂chartLebesgue n, ∀ S : D, x ∈ S.val → P x :=
    ae_all_iff.mpr fun S => (hsub S.property).2
  filter_upwards [ha] with x hx
  intro hu
  obtain ⟨S,ho,hs,hp⟩ := h x hu
  have hD : x ∈ ⋃₀ D := hunion.symm ▸ Set.mem_sUnion.mpr ⟨S,⟨ho,hp⟩,hs⟩
  obtain ⟨T,hT,ht⟩ := Set.mem_sUnion.mp hD
  exact hx ⟨T,hT⟩ ht

/-- Choose values of the continuous germs, prove chart compatibility by
uniqueness on open intersections, and recover the a.e. statement by a
countable subcover of each coordinate domain. -/
theorem glueScalarRepresentatives (f : Y → ℝ)
    (ht : ∀ (c d : Patch n Y) (P : Coord n → Prop),
      (∀ᵐ z ∂chartLebesgue n, z ∈ d.dom → P z) →
      ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → c.param z ∈ chartSet d → P (changeParam c d z))
    (hl : ∀ (c : Patch n Y) (p : Coord n), p ∈ c.dom →
      ∃ b : ℝ, 0 < b ∧ closedBall p b ⊆ c.dom ∧ ∃ u : Coord n → ℝ, ContDiff ℝ ∞ u ∧
        ∀ᵐ z ∂chartLebesgue n, z ∈ ball p b → (f ∘ c.param) z = u z) :
    ∃ g : smoothFunctions n Y, ∀ c : Patch n Y,
      ∀ᵐ z ∂chartLebesgue n, z ∈ c.dom → (f ∘ c.param) z = (g.val ∘ c.param) z := by
  have hv (y : Y) : ∃ v : ℝ, ∀ (c : Patch n Y) (x : Coord n), x ∈ c.dom → c.param x = y →
      ∀ g : Coord n → ℝ, IsScalarGerm f c x g → v = g x := by
    obtain ⟨d,z,hz,rfl⟩ := patch_cover (n := n) y
    obtain ⟨b,hb,_,g,hg,ha⟩ := hl d z hz
    have hm : IsScalarGerm f d z g :=
      ⟨hg.continuous.continuousAt,_,ball_mem_nhds z hb,ha⟩
    refine ⟨g z,fun c x hx he w hw => ?_⟩
    obtain ⟨k,hk,hv⟩ := transport_scalar_germ ht hx hz he hm
    exact hv.symm.trans (common_value hk hw)
  choose g hg using hv
  have he (c : Patch n Y) (p : Coord n) (hp : p ∈ c.dom) :
      ContDiffAt ℝ ∞ (g ∘ c.param) p ∧ ∃ S : Set (Coord n), IsOpen S ∧ p ∈ S ∧
        ∀ᵐ x ∂chartLebesgue n, x ∈ S → (f ∘ c.param) x = (g ∘ c.param) x := by
    obtain ⟨b,hb,hs,u,hu,ha⟩ := hl c p hp
    have hgu (x : Coord n) (hx : x ∈ ball p b) : (g ∘ c.param) x = u x :=
      hg _ c x (hs (ball_subset_closedBall hx)) rfl u
        ⟨hu.continuous.continuousAt,_,isOpen_ball.mem_nhds hx,ha⟩
    have hn : g ∘ c.param =ᶠ[𝓝 p] u := by
      filter_upwards [ball_mem_nhds p hb] with x hx using hgu x hx
    exact ⟨hu.contDiffAt.congr_of_eventuallyEq hn,_,isOpen_ball,mem_ball_self hb,
      ha.mono fun x hx h => (hx h).trans (hgu x h).symm⟩
  have hc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨c,z,hz,rfl⟩ := patch_cover (n := n) y
    intro U hU
    apply mem_of_superset (param_nhds c hz ((he c z hz).1.continuousAt hU))
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  exact ⟨⟨g,hc,fun c x hx => (he c x hx).1.contDiffWithinAt⟩,
    fun c => countable_ae fun x hx => (he c x hx).2⟩

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
