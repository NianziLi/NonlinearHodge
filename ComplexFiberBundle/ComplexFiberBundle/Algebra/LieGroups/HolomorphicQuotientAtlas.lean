import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Holomorphic quotient charts from the sheets of a local homeomorphism -/

noncomputable section
open Set Filter
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry

namespace HolomorphicQuotientAtlas

variable {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace Q]
variable {q : W → Q} (localHomeo : IsLocalHomeomorph q) (onto : Function.Surjective q)
local notation "J" => 𝓘(ℂ,W)

private def sheet (x : Q) : OpenPartialHomeomorph Q W :=
  ((localHomeo (onto x).choose).choose).symm

omit [NormedSpace ℂ W] in
private theorem sheet_mem (x : Q) : x ∈ (sheet localHomeo onto x).source := by
  let e := (localHomeo (onto x).choose).choose
  have he : (e : W → Q) = q := (localHomeo (onto x).choose).choose_spec.2.symm
  have h := e.map_source (localHomeo (onto x).choose).choose_spec.1
  change x ∈ e.target
  rw [← (onto x).choose_spec,← congrFun he (onto x).choose]
  exact h

omit [NormedSpace ℂ W] in
private theorem sheet_symm (x : Q) : ((sheet localHomeo onto x).symm : W → Q) = q :=
  (localHomeo (onto x).choose).choose_spec.2.symm

/-- The chosen open sheets form an atlas on the actual quotient. -/
def chartedSpace : ChartedSpace W Q where
  atlas := range (sheet localHomeo onto)
  chartAt := sheet localHomeo onto
  mem_chart_source := sheet_mem localHomeo onto
  chart_mem_atlas x := ⟨x,rfl⟩

private theorem transition_smooth (transitive : ∀ a b : W, q a = q b →
    ∃ g : W → W, ContDiff ℂ ⊤ g ∧ q ∘ g = q ∧ g a = b) (x y : Q) :
    ContDiffOn ℂ ⊤ ((sheet localHomeo onto x).symm.trans (sheet localHomeo onto y))
      ((sheet localHomeo onto x).symm.trans (sheet localHomeo onto y)).source := by
  intro w hw
  let E := sheet localHomeo onto x
  let D := sheet localHomeo onto y
  have hE : w ∈ E.target := hw.1
  have hD : q w ∈ D.source := by
    have hw' : E.symm w ∈ D.source := hw.2
    simpa only [show (E.symm : W → Q) = q from sheet_symm localHomeo onto x] using hw'
  have qD : q (D (q w)) = q w :=
    (congrFun (sheet_symm localHomeo onto y) _).symm.trans (D.left_inv hD)
  obtain ⟨g,hg,inv,hval⟩ := transitive w (D (q w)) qD.symm
  have hwD : g w ∈ D.target := by rw [hval]; exact D.map_source hD
  apply ContDiffAt.contDiffWithinAt
  apply (hg.contDiffAt (x := w)).congr_of_eventuallyEq
  filter_upwards [hg.continuous.continuousAt.eventually_mem (D.open_target.mem_nhds hwD)]
    with t ht
  change D (E.symm t) = g t
  have ht' : D.symm (g t) = E.symm t := by
    calc
      _ = q (g t) := congrFun (sheet_symm localHomeo onto y) _
      _ = q t := congrFun inv _
      _ = E.symm t := (congrFun (sheet_symm localHomeo onto x) _).symm
  rw [← ht', D.right_inv ht]

/-- The quotient atlas is holomorphic when points in each fiber are
related by holomorphic transformations of the uniformizing space. -/
theorem isManifold (transitive : ∀ a b : W, q a = q b →
    ∃ g : W → W, ContDiff ℂ ⊤ g ∧ q ∘ g = q ∧ g a = b) :
    letI := chartedSpace localHomeo onto
    IsManifold J ⊤ Q := by
  letI := chartedSpace localHomeo onto
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range (sheet localHomeo onto) at he
  change e' ∈ range (sheet localHomeo onto) at he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  simpa only [mfld_simps] using transition_smooth localHomeo onto transitive x y

/-- The map of representatives is holomorphic for the quotient atlas. -/
theorem holomorphic_projection (transitive : ∀ a b : W, q a = q b →
    ∃ g : W → W, ContDiff ℂ ⊤ g ∧ q ∘ g = q ∧ g a = b) :
    letI := chartedSpace localHomeo onto
    ContMDiff J J ⊤ q := by
  letI := chartedSpace localHomeo onto
  letI := isManifold localHomeo onto transitive
  intro w
  let x := q w
  let E := sheet localHomeo onto x
  have hx : x ∈ E.source := sheet_mem localHomeo onto x
  have qE : q (E x) = x :=
    (congrFun (sheet_symm localHomeo onto x) _).symm.trans (E.left_inv hx)
  obtain ⟨g,hg,inv,hy⟩ := transitive w (E x) qE.symm
  have hgE : g w ∈ E.target := hy.symm ▸ E.map_source hx
  have hc : ContMDiffOn J J ⊤ E.symm E.target := contMDiffOn_chart_symm
  have H := ((hc _ hgE).contMDiffAt (E.open_target.mem_nhds hgE)).comp w hg.contDiffAt.contMDiffAt
  apply H.congr_of_eventuallyEq
  filter_upwards [hg.continuous.continuousAt.eventually_mem (E.open_target.mem_nhds hgE)]
    with z hz
  exact ((congrFun (sheet_symm localHomeo onto x) (g z)).trans (congrFun inv z)).symm

/-- When the transformations between lifts are biholomorphisms, the
projection itself is a local biholomorphism at every representative. -/
theorem localDiffeomorph
    (transitive : ∀ a b : W, q a = q b → ∃ g : W ≃ₜ W,
      ContDiff ℂ ⊤ g ∧ ContDiff ℂ ⊤ g.symm ∧ q ∘ g = q ∧ g a = b) :
    letI := chartedSpace localHomeo onto
    IsLocalDiffeomorph J J ⊤ q := by
  letI := chartedSpace localHomeo onto
  letI := isManifold localHomeo onto
    (fun a b h => by
      obtain ⟨g,hg,_,hInv,hval⟩ := transitive a b h
      exact ⟨g,hg,hInv,hval⟩)
  intro w
  let x := q w
  let E := sheet localHomeo onto x
  have hx : x ∈ E.source := sheet_mem localHomeo onto x
  have qE : q (E x) = x :=
    (congrFun (sheet_symm localHomeo onto x) _).symm.trans (E.left_inv hx)
  obtain ⟨g,hg,hgs,inv,hy⟩ := transitive w (E x) qE.symm
  let D := g.toOpenPartialHomeomorph.trans E.symm
  have hs : D.source = g ⁻¹' E.target := by simp [D,OpenPartialHomeomorph.trans_source]
  have ht : D.target = E.source := by simp [D,OpenPartialHomeomorph.trans_target]
  have hf : ContMDiffOn J J ⊤ D D.source := by
    have h : ContMDiffOn J J ⊤ E.symm E.target := contMDiffOn_chart_symm
    rw [hs]
    exact h.comp hg.contMDiff.contMDiffOn (fun z hz => hz)
  have hi : ContMDiffOn J J ⊤ D.symm D.target := by
    have h : ContMDiffOn J J ⊤ E E.source := contMDiffOn_chart
    rw [ht]
    change ContMDiffOn J J ⊤ ((g.symm : W → W) ∘ E) E.source
    have smooth : ContMDiffOn J J ⊤ (g.symm : W → W) univ := hgs.contMDiff.contMDiffOn
    exact smooth.comp h (fun _ _ => mem_univ _)
  let P : PartialDiffeomorph J J W Q ⊤ :=
    { D.toPartialEquiv with
      open_source := D.open_source
      open_target := D.open_target
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hi }
  have hmem : w ∈ D.source := by
    rw [hs]
    change g w ∈ E.target
    rw [hy]
    exact E.map_source hx
  refine ⟨P,hmem,fun z _ => ?_⟩
  change q z = E.symm (g z)
  exact ((congrFun (sheet_symm localHomeo onto x) (g z)).trans (congrFun inv z)).symm

end HolomorphicQuotientAtlas

end NonlinearHodge.PaperGeometry
