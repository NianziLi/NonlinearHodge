import ComplexFiberBundle.Geometry.PeriodMaps.StructureBaseChange

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold TensorProduct
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

variable {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T]

section Products
variable {f : X → S} {h : Y → T} {e : Y → X} {g : T → S} (q : PullSquare f h e g)

def toChanged (y : Y) : ChangedSpace f g := ⟨(h y,e y),(q.comm y).symm⟩

theorem toChanged_continuous : Continuous (toChanged q) :=
  (q.hh.prodMk q.he).subtype_mk _

variable [T2Space X] (p : Products h)

include p in
/-- The fiber coordinate of the inverse has compact target and closed graph. -/
theorem toChanged_homeomorphism (hb : Function.Bijective (toChanged q)) :
    ∃ H : Y ≃ₜ ChangedSpace f g, ∀ y, H y = toChanged q y := by
  let v := Equiv.ofBijective (toChanged q) hb
  have hv (z : ChangedSpace f g) : h (v.symm z) = z.val.1 :=
    congrArg (fun u : ChangedSpace f g => u.val.1) (v.apply_symm_apply z)
  have hu (z : ChangedSpace f g) : e (v.symm z) = z.val.2 :=
    congrArg (fun u : ChangedSpace f g => u.val.2) (v.apply_symm_apply z)
  refine ⟨⟨v,toChanged_continuous q,?_⟩,fun _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro z₀
  let t := z₀.val.1
  let c := p.chart t
  let D := {z : ChangedSpace f g | z.val.1 ∈ c.U}
  have hd : IsOpen D := c.openSet.preimage (continuous_fst.comp continuous_subtype_val)
  let b : D → ↥c.U := fun z => ⟨z.val.val.1,z.property⟩
  let r : D → ↥(h ⁻¹' c.U) := fun z => ⟨v.symm z.val,by
    change h (v.symm z.val) ∈ c.U
    rw [hv]
    exact z.property⟩
  let w : D → p.C t := fun z => (c.chart (r z)).2
  let a : D × p.C t → Y := fun x => (c.chart.symm (b x.1,x.2)).val
  have hb' : Continuous b :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have ha : Continuous a := continuous_subtype_val.comp (c.chart.symm.continuous.comp
    ((hb'.comp continuous_fst).prodMk continuous_snd))
  have har (z : D) : a (z,w z) = v.symm z.val := by
    have h₁ : b z = (c.chart (r z)).1 := Subtype.ext
      ((c.over (r z)).trans (hv z.val)).symm
    change (c.chart.symm (b z,(c.chart (r z)).2)).val = (r z).val
    rw [h₁,Prod.mk.eta,c.chart.symm_apply_apply]
  have hw : Continuous w := by
    apply continuous_of_isClosed_graph
    have eq : Function.graph w = {x : D × p.C t | e (a x) = x.1.val.val.2} := by
      ext ⟨z,d⟩
      change w z = d ↔ e (a (z,d)) = z.val.val.2
      constructor
      · rintro rfl
        rw [har,hu]
      · intro he
        have h₁ : toChanged q (a (z,d)) = z.val :=
          Subtype.ext (Prod.ext (c.symm_over (b z,d)) he)
        have h₂ : a (z,d) = v.symm z.val :=
          hb.injective (h₁.trans (v.apply_symm_apply _).symm)
        have h₃ : r z = c.chart.symm (b z,d) := Subtype.ext h₂.symm
        change (c.chart (r z)).2 = d
        rw [h₃,c.chart.apply_symm_apply]
    rw [eq]
    exact isClosed_eq (q.he.comp ha) (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
  have hc : ContinuousOn v.symm D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ha.comp (continuous_id.prodMk hw)).congr har
  exact hc.continuousAt (hd.mem_nhds (show z₀ ∈ D from c.center))

end Products

variable {E F D Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
variable (q : PullSquare f h e g)
    (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e) (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,Z) 1 Y]
variable [T2Space X] [T2Space Y] (hc : AnalyticCartesian F D Z f h e g)
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) 1 S] [IsManifold 𝓘(ℂ,F) 1 T]
    (sf : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
    (df : 1 = Module.finrank ℂ D - Module.finrank ℂ E)
    (pf : SmoothProjectiveCurves f)
    (sh : ∀ y, Function.Surjective (mfderiv 𝓘(ℂ,Z) 𝓘(ℂ,F) h y))
    (dh : 1 = Module.finrank ℂ Z - Module.finrank ℂ F)
    (ph : SmoothProjectiveCurves h)

include hf hh he hc sf df sh dh ph in
/-- A Cartesian square of complex curve families is also a topological
pullback. Its comparison with the standard pullback is the given pair. -/
theorem analyticCartesian_homeomorphism :
    ∃ H : Y ≃ₜ ChangedSpace f g, ∀ y, H y = toChanged q y := by
  obtain ⟨U,k,hk⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hf.mdifferentiable (by simp)) sf (by simpa [Coord] using df)
  obtain ⟨V,l,hl⟩ := holomorphic_submersion_atlas (V := Coord 1)
    (hh.mdifferentiable (by simp)) sh (by simpa [Coord] using dh)
  have hb (t : T) : Function.Bijective (fiberMap q t) := by
    obtain ⟨v,_,hr,hl'⟩ := fiberMap_inverse k hk l hl q he hc t
    exact ⟨hl'.injective, hr.surjective⟩
  apply toChanged_homeomorphism q (productsOfCurve ph)
  constructor
  · intro a b hab
    have h₁ : h a = h b := congrArg (fun z : ChangedSpace f g => z.val.1) hab
    have h₂ : e a = e b := congrArg (fun z : ChangedSpace f g => z.val.2) hab
    have eq : (⟨a,rfl⟩ : CurveFiber h (h a)) = ⟨b,h₁.symm⟩ :=
      (hb (h a)).injective (Subtype.ext h₂)
    exact congrArg Subtype.val eq
  · intro z
    obtain ⟨y,hy⟩ := (hb z.val.1).surjective ⟨z.val.2,z.property.symm⟩
    exact ⟨y.val,Subtype.ext (Prod.ext y.property (congrArg Subtype.val hy))⟩

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
