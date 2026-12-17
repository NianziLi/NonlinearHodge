import ComplexFiberBundle.Geometry.HodgeVariation.HiggsGroupComparison
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsClassQuadratic
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalGauge
import ComplexFiberBundle.Geometry.Energy.HiggsCocycles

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

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000

/-- Holomorphic sections and their actual coefficients on a curve atlas. -/
structure FramedAtlas (A : Atlas P E S G ι) (j : CurveAtlas S κ)
    (H : Charts G Z η) (u : FixedTensor ι E Z) where
  σ : κ → ℂ → P
  φ : κ → ℂ → Z
  frame : ∀ i z, z ∈ (j.e i).target → FrameGerm A (j.e i) u (σ i) z (φ i z)
  hol : ∀ i z, z ∈ (j.e i).target → DifferentiableAt ℂ (φ i) z
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∃ g : ℂ → G, GroupAt H g (j.e i x) ∧
    ∀ᶠ z in 𝓝 (j.e i x), σ k (j.e k ((j.e i).symm z)) = A.R (g z) (σ i z)

/-- Refinement by shrinking coordinate patches, keeping both coordinate functions. -/
structure Refines (j : CurveAtlas S κ) {δ : Type*} (l : CurveAtlas S δ) (ρ : δ → κ) : Prop where
  eq : ∀ i, ⇑(l.e i) = ⇑(j.e (ρ i))
  inv : ∀ i, ⇑(l.e i).symm = ⇑(j.e (ρ i)).symm
  source : ∀ i, (l.e i).source ⊆ (j.e (ρ i)).source
  target : ∀ i, (l.e i).target ⊆ (j.e (ρ i)).target

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem jointAt_slice {v : Loc Q → Z} {z : ℂ} {t : Q.Pts}
    (hv : jointAt (D := Q) v (z,t)) :
    DifferentiableAt ℂ (fun y => v (y,t)) z := by
  obtain ⟨g,hg,he⟩ := hv
  have hd : DifferentiableAt ℂ (fun y : ℂ => (y,t.val)) z :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  apply (hg.self_of_nhds.comp z hd).congr_of_eventuallyEq
  have hc : ContinuousAt (fun y : ℂ => (y,t)) z := continuousAt_id.prodMk continuousAt_const
  exact hc.eventually he

omit [Group G] [IsTopologicalGroup G] in
theorem jointGroupAt_slice {v : Loc Q → G} {z : ℂ} {t : Q.Pts}
    (hv : jointGroupAt (D := Q) H v (z,t)) :
    GroupAt H (fun y => v (y,t)) z := by
  have hc : ContinuousAt (fun y : ℂ => (y,t)) z := continuousAt_id.prodMk continuousAt_const
  have hd : ContinuousAt v ((fun y : ℂ => (y,t)) z) := hv.1
  exact ⟨hd.tendsto.comp hc.tendsto,fun i hi => jointAt_slice (hv.2 i hi)⟩

omit [IsTopologicalGroup G] in
theorem frames_refinement {r : Q.Pts → Subtype (stablePair A j.e H e F)}
    {f : Frames Q (fun _ => P) κ Z}
    (hf : familyIn (D := Q) (fun _ => A) (fun _ => j.e) H (fun t => (r t).val) f)
    (t : Q.Pts) :
    ∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧
      Nonempty (FramedAtlas A l H (r t).val) := by
  let U (i : κ × ℂ) := {z : ℂ | (z,t) ∈ f.domain i.1 (i.2,t)}
  have hU (i : κ × ℂ) : IsOpen (U i) :=
    (hf.1 i.1 (i.2,t)).1.preimage (continuous_id.prodMk continuous_const)
  let C (i : κ × ℂ) := ((j.e i.1).symm.restrOpen (U i) (hU i)).symm
  have cv (x : S) : ∃ i, x ∈ (C i).source := by
    obtain ⟨i,hi⟩ := j.cover x
    exact ⟨(i,j.e i x),hi,(hf.1 i (j.e i x,t)).2 ((j.e i).map_source hi)⟩
  let l : CurveAtlas S (κ × ℂ) := ⟨C,cv,
    fun i k x hi hk => j.compatible i.1 k.1 x hi.1 hk.1⟩
  let σ (i : κ × ℂ) := f.lift i.1 (i.2,t) t
  let φ (i : κ × ℂ) := fun z => f.coeff i.1 (i.2,t) (z,t)
  refine ⟨l,⟨fun _ => rfl,fun _ => rfl,fun _ _ h => h.1,fun _ _ h => h.1⟩,
    ⟨⟨σ,φ,?_,?_,?_⟩⟩⟩
  · intro i z hz
    have hs := frameGerm_of_family (r := r) hf (i.2,t) t (k := i.1) (z := z) hz.2
    exact ⟨⟨hz,hs.1.2⟩,hs.2⟩
  · intro i z hz
    exact jointAt_slice (hf.2.1 i.1 (i.2,t) (z,t) hz.2).2
  · intro i k x hi hk
    have hm : meets (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
        (j.e i.1 x,t) := by
      change (j.e i.1).symm (j.e i.1 x) ∈ (j.e k.1).source
      rw [(j.e i.1).left_inv hi.1]
      exact hk.1
    have hd : transition (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
        (j.e i.1 x,t) ∈ f.domain k.1 (k.2,t) := by
      change (j.e k.1 ((j.e i.1).symm (j.e i.1 x)),t) ∈ _
      rw [(j.e i.1).left_inv hi.1]
      exact hk.2
    obtain ⟨g,hg,he⟩ := hf.2.2 i.1 (i.2,t) k.1 (k.2,t) (j.e i.1 x,t) hi.2 hm hd
    have hc : ContinuousAt (fun z : ℂ => (z,t)) (j.e i.1 x) :=
      continuousAt_id.prodMk continuousAt_const
    exact ⟨_,jointGroupAt_slice hg,hc.eventually he⟩

omit [IsTopologicalGroup G] in
theorem fiber_refinement (w : Fiber F A j.e H e) :
    ∃ r : Subtype (stablePair A j.e H e F), Quot.mk _ r = w.val ∧
      ∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧
        Nonempty (FramedAtlas A l H r.val) := by
  obtain ⟨r,hr,f,hf⟩ := w.property
  let o : (Parameter.affine 0).Pts := ⟨0,Set.mem_univ _⟩
  exact ⟨r o,hr o,frames_refinement (j := j) (r := r) hf o⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
