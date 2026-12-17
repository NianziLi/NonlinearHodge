import ComplexFiberBundle.Geometry.PeriodMaps.PeriodVectorGerms
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodOrbitGerms

noncomputable section
open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] (g : T → S) (t : T)

variable (i : I) (hi : g t ∈ (V.ch i).base.source) (hc : ContinuousAt g t)
  (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) u)

/-- Inverse coordinates of a family of vectors in the B frame. -/
def inverseB (v : T → D k) (u : T) : Point S k :=
  (V.ch i).coord.symm ((V.ch i).base (g u),v u)

include hi hc hg in
theorem inverseB_hol {v : T → D k} (hv : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ v u) :
    ∀ᶠ u in 𝓝 t, V.PointHolAt (V.inverseB g i v) u ∧
      (V.inverseB g i v u).base = g u ∧
      (V.ch i).coord (V.inverseB g i v u) = ((V.ch i).base (g u),v u) := by
  let c := V.ch i
  let z := fun u => (c.base (g u),v u)
  filter_upwards [hc.eventually_mem (c.base.open_source.mem_nhds hi), hg, hv]
    with u hu hgu hvu
  have hz : z u ∈ c.coord.target := (c.target_iff _).mpr (c.base.map_source hu)
  have hd : DifferentiableAt ℂ z u := hgu.prodMk hvu
  refine ⟨⟨(c.coord.symm.continuousAt hz).comp hd.continuousAt,fun j hj => ?_⟩,
    (c.coord_base hz).trans (c.base.left_inv hu),c.coord.right_inv hz⟩
  exact (V.bHol i j (z u) hz hj).comp u hd

/-- Germ of the actual quotient map in one B frame, with prescribed base germ. -/
def projectGerm (hi : g t ∈ (V.ch i).base.source) (hc : ContinuousAt g t)
    (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) u)
    (a : ↥(vectorGerms t (D k))) : V.OrbitGerm g t :=
  ⟨Germ.map₂ (fun s v => orbitMap V.fiber ((V.ch i).coord.symm ((V.ch i).base s,v)))
      (Germ.ofFun g) a.val, by
    obtain ⟨v,he,hv⟩ := a.property
    rw [← he]
    exact ⟨orbitMap V.fiber ∘ V.inverseB g i v,rfl,V.holomorphic_lift_iff.mpr
      ⟨V.inverseB g i v, (V.inverseB_hol g t i hi hc hg hv).mono
        fun _ h => ⟨h.1,rfl,h.2.1⟩⟩⟩⟩

theorem projectGerm_val (a : ↥(vectorGerms t (D k))) :
    (V.projectGerm g t i hi hc hg a).val =
      Germ.map₂ (fun s v => orbitMap V.fiber ((V.ch i).coord.symm ((V.ch i).base s,v)))
        (Germ.ofFun g) a.val := rfl

theorem projectGerm_surjective : Function.Surjective (V.projectGerm g t i hi hc hg) := by
  intro y
  obtain ⟨f,ef,hf⟩ := y.property
  obtain ⟨b,hb⟩ := V.holomorphic_lift_iff.mp hf
  let c := V.ch i
  have hs : ∀ᶠ u in 𝓝 t, b u ∈ c.coord.source := by
    filter_upwards [hb,hc.eventually_mem (c.base.open_source.mem_nhds hi)] with u hu hgu
    exact (c.source_iff _).mpr (hu.2.2.symm ▸ hgu)
  let v := fun u => (c.coord (b u)).2
  have hv : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ v u := by
    filter_upwards [hb,hs] with u hu hbu
    exact (hu.1.2 i hbu).snd
  refine ⟨⟨Germ.ofFun v,v,rfl,hv⟩,Subtype.ext ?_⟩
  rw [ef]
  change Germ.ofFun (l := 𝓝 t) (fun u => orbitMap V.fiber (c.coord.symm
    (c.base (g u), (c.coord (b u)).2))) = Germ.ofFun f
  apply Germ.coe_eq.mpr
  filter_upwards [hb,hs] with u hu hbu
  have e : c.base (g u) = (c.coord (b u)).1 := by
    rw [← hu.2.2,c.coord_eq _ ((c.source_iff _).mp hbu)]
  rw [e,Prod.mk.eta,c.coord.left_inv hbu,hu.2.1]

theorem projectGerm_eq_iff (a b : ↥(vectorGerms t (D k))) :
    V.projectGerm g t i hi hc hg a = V.projectGerm g t i hi hc hg b ↔
      ∃ n : ZVec k, b.val - a.val =
        Germ.ofFun (fun u => ((V.ch i).loc ((V.ch i).base (g u))).p (integerIn k n)) := by
  obtain ⟨v,ev,hv⟩ := a.property
  obtain ⟨w,ew,hw⟩ := b.property
  let c := V.ch i
  have h₁ := V.inverseB_hol g t i hi hc hg hv
  have h₂ := V.inverseB_hol g t i hi hc hg hw
  rw [Subtype.ext_iff,projectGerm_val,projectGerm_val,← ev,← ew]
  change Germ.ofFun (l := 𝓝 t) (orbitMap V.fiber ∘ V.inverseB g i v) =
    Germ.ofFun (orbitMap V.fiber ∘ V.inverseB g i w) ↔ ∃ n : ZVec k,
      Germ.ofFun (l := 𝓝 t) (fun u => w u - v u) =
        Germ.ofFun (fun u => (c.loc (c.base (g u))).p (integerIn k n))
  rw [Germ.coe_eq]
  constructor
  · intro eq
    have hbase : (V.inverseB g i v t).base ∈ c.base.source := by
      rw [h₁.self_of_nhds.2.1]
      exact hi
    obtain ⟨n,hn⟩ := V.local_difference h₁.self_of_nhds.1.1 h₂.self_of_nhds.1.1 eq i hbase
    refine ⟨n,Germ.coe_eq.mpr ?_⟩
    filter_upwards [hn,h₁,h₂] with u hu hvu hwu
    have h := hu.2
    rw [hvu.2.2,hwu.2.2,hvu.2.1] at h
    exact h
  · rintro ⟨n,hn⟩
    filter_upwards [Germ.coe_eq.mp hn,hc.eventually_mem (c.base.open_source.mem_nhds hi)]
      with u hu hgu
    have hz : (c.base (g u),v u) ∈ c.coord.target :=
      (c.target_iff _).mpr (c.base.map_source hgu)
    have he : c.slide n (c.base (g u),v u) = (c.base (g u),w u) := by
      exact Prod.ext rfl ((add_comm _ _).trans (sub_eq_iff_eq_add.mp hu).symm)
    have h := c.orbit_slide_target n hz
    rw [he] at h
    exact h.symm

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
end
