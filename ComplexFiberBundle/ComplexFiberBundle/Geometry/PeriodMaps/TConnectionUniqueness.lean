import ComplexFiberBundle.Geometry.PeriodMaps.TConnectionPeriods

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection

open LocalSheaf Flat RelativeDifferential ZeroHiggs
open ComplexFiberBundle.Geometry.PeriodMaps.RelativeCurve

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S X D E : Type} [TopologicalSpace S] [TopologicalSpace X] {f : X → S}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f)
  {V : Opens S}

variable {t : S → ℂ} {a a' : Logarithms hf V} {α : LocalForms hf a}
    {α' : LocalForms hf a'} {c c' : BasicCocycle hf V}

/-- The cochain witnessing equality on the common refinement can be
read off any two splittings in unrestricted functions. -/
theorem compare_lifts {F : Cech.Coeff X ℂ} {U : Opens X} (cg : CompareGerms F F)
    {u v : Cech.Cocycle F U} {l : u.I → X → ℂ} {m : v.I → X → ℂ}
    (hl : Splits u l) (hm : Splits v m) (e : Cech.cl u = Cech.cl v) :
    ∃ b : X → ℂ, ∀ i j z, z ∈ U → z ∈ u.patch i → z ∈ v.patch j →
      m j - l i - b ∈ F z := by
  have eq : clQ (GeometricLeray.encode cg u l hl) =
      clQ (GeometricLeray.encode cg v m hm) := by
    rw [← comparison_rep,← comparison_rep,e]
  obtain ⟨b,hb⟩ := (eq_classes _ _).mp eq
  refine ⟨b,?_⟩
  intro i j z hz hi hj
  have h : selected v m z - selected u l z - b ∈ F z := hb z hz
  convert (F z).add_mem
    ((F z).sub_mem h (primitive_on_patch cg v m hm j z hz hj))
    (primitive_on_patch cg u l hl i z hz hi) using 1
  abel

/-- Two logarithmic frames for the same object on a common cover. -/
def GaugeRelated (t : S → ℂ) (a : Logarithms hf V) (α : LocalForms hf a)
    (a' : Logarithms hf V) (α' : LocalForms hf a') : Prop :=
  ∃ (A : Logarithms hf V) (β : LocalForms hf A),
    Compatible hf t A β ∧ Nonempty (Gauge hf t a α A β) ∧ Nonempty (Gauge hf t a' α' A β)

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,E) 1 S]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x))
  (dim : 1 = Module.finrank ℂ D - Module.finrank ℂ E)

variable (family : SmoothProjectiveCurves f)

include surj dim family in
/-- The only obstruction remaining after matching both cocycles
is a global holomorphic function upstairs. Its relative derivative
vanishes by compactness of the fibers. -/
theorem gauge_unique (ht : Parameter E V t)
    (e : Compatible hf t a α) (P : Resolves hf t a α c) (Q : Resolves hf t a' α' c')
    (ea : Cech.cl a = Cech.cl a') (ec : Cech.cl c = Cech.cl c') :
    GaugeRelated hf t a α a' α' := by
  classical
  let U := preOpen hf.continuous V
  obtain ⟨b,hb⟩ := compare_lifts (oxCompare D) (freeLift_diff a) (freeLift_diff a') ea
  obtain ⟨w,hw⟩ := compare_lifts (invCoeff_germs f (analyticCoordinates E))
    (splitting hf P) (splitting hf Q) ec
  let I := c.I × c'.I
  let B (i : I) := freeLift a' (Q.r i.2) - freeLift a (P.r i.1) - b
  let W (i : I) := c.patch i.1 ⊓ c'.patch i.2
  have cov (z : X) (hz : z ∈ U) : ∃ i : I, z ∈ W i := by
    obtain ⟨i,hi⟩ := c.cover z hz
    obtain ⟨j,hj⟩ := c'.cover z hz
    exact ⟨(i,j),hi,hj⟩
  have hol (i : I) (z : X) (hz : z ∈ U) (hi : z ∈ W i) : B i ∈ oxCoeff D X z :=
    hb _ _ z hz (P.sub _ hi.1) (Q.sub _ hi.2)
  let g := w - (t ∘ f) * b
  let H (i : I) := (t ∘ f) * B i - (Q.h i.2 - P.h i.1)
  have hH (i : I) (z : X) (hz : z ∈ U) (hi : z ∈ W i) : H i - g ∈ basic E f z := by
    convert hw i.1 i.2 z hz hi.1 hi.2 using 1
    unfold H B g
    ring
  have hG (z : X) (hz : z ∈ U) : g ∈ oxCoeff D X z := by
    obtain ⟨i,hi⟩ := cov z hz
    have r : H i - g ∈ oxCoeff D X z := analyticToOx E D hf z _ (hH i z hz hi)
    have s : H i ∈ oxCoeff D X z := (oxCoeff D X z).sub_mem
      (mul_mem (param_mem hf ht hz) (hol i z hz hi))
      ((oxCoeff D X z).sub_mem (Q.hol _ z hz hi.2) (P.hol _ z hz hi.1))
    simpa only [sub_sub_cancel] using (oxCoeff D X z).sub_mem s r
  have hbase := saturated_basic D E family hf surj dim V g hG
  let A : Logarithms hf V :=
    { I := I
      patch := W
      cover := cov
      val i j := a'.val (Q.r i.2) (Q.r j.2)
      reg i j z hz hi hj := a'.reg _ _ z hz (Q.sub _ hi.2) (Q.sub _ hj.2)
      cycle i j k z hz hi hj hk := a'.cycle _ _ _ z hz
        (Q.sub _ hi.2) (Q.sub _ hj.2) (Q.sub _ hk.2) }
  have le (i : I) : U ⊓ W i ≤ U ⊓ a'.patch (Q.r i.2) :=
    inf_le_inf_left _ (inf_le_right.trans (Q.sub _))
  let β : LocalForms hf A := fun i => Omega.res (le i) (α' (Q.r i.2))
  have eβ (i : I) (x : X) (d : Projection D E f x) (z : X) (hz : z ∈ U) (hi : z ∈ W i) :
      (β i).coeff x d z = (α' (Q.r i.2)).coeff x d z := by
    have m : z ∈ preOpen hf.continuous V ⊓ A.patch i := ⟨hz,hi⟩
    simp only [β,Omega.res,ite_eq_left m]
  have G : Nonempty (Gauge hf t a α A β) := by
    refine ⟨⟨fun i => P.r i.1,fun i => inf_le_left.trans (P.sub _),B,hol,?_,?_⟩⟩
    · intro i j z hz hi hj
      change a'.val _ _ z = a.val _ _ z + (B j z - B i z)
      rw [← freeLift_diff a' _ _ z hz (Q.sub _ hi.2) (Q.sub _ hj.2),
        ← freeLift_diff a _ _ z hz (P.sub _ hi.1) (P.sub _ hj.1)]
      simp only [B,Pi.sub_apply]
      abel
    · intro i x d z hz hi hd
      have k : H i ∈ basic E f z := by
        simpa only [sub_add_cancel] using (basic E f z).add_mem (hH i z hz hi) (hbase z hz)
      have q := Q.hol _ z hz hi.2
      have p := P.hol _ z hz hi.1
      have h := ((same_deriv d hd (mul_mem (param_mem hf ht hz) (hol i z hz hi))
        ((oxCoeff D X z).sub_mem q p)).mp k).eq_of_nhds
      rw [deriv_param_mul hf ht d hd hz (hol i z hz hi),deriv_sub d hd q p,
        Q.dh _ x d z hz hi.2 hd,P.dh _ x d z hz hi.1 hd] at h
      rw [eβ i x d z hz hi,h]
      abel
  refine ⟨A,β,gauge_compatible hf G.some e,G,⟨⟨fun i => Q.r i.2,
    fun i => inf_le_right.trans (Q.sub _),fun _ => 0,fun _ z _ _ => (oxCoeff D X z).zero_mem,
    ?_,?_⟩⟩⟩
  · intro i j z _ _ _
    simp only [Pi.zero_apply,sub_self,add_zero]
    rfl
  · intro i x d z hz hi hdz
    have hd : d.deriv 0 z = 0 := by
      have k := deriv_sub d hdz (P.hol _ z hz hi.1) (P.hol _ z hz hi.1)
      rwa [sub_self,sub_self] at k
    rw [eβ i x d z hz hi,hd,mul_zero,add_zero]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology.TConnection
end
