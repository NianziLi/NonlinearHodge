import NonlinearBKNMorphism.Analysis.ChernLu.GeneralPath
import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz
import NonlinearBKNMorphism.Analysis.ChernLu.GeneralConnection

/-!
# Canonical suspension charts for a holomorphic representation

The diagonal quotient uses the universal path-class cover. Its
holomorphic readout and the actual product splitting realize the
geometric data required for the Schwarz computation.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General.Representation

open Filter Set NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff

universe u
variable {K : PointedBase.{u}}


/-- The action induced by the monodromy representation. -/
scoped instance action (L : Representation K) : MulAction K.PiOne L.Y.carrier where
  smul := monodromy L
  one_smul := monodromy_one L
  mul_smul := monodromy_mul L

variable (L : Representation K)

local instance underlying (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

abbrev D (K : PointedBase.{u}) := PathCover.atlas K

def suspension :
    Schwarz.Suspension K.PiOne (Canonical.cover K) L.Y (L.project (D K)) where
  π := (D K).π
  onto := PathCover.surjective K
  invariant γ p := (D K).π_move γ p
  transitive p q h := by
    obtain ⟨γ,hγ⟩ := CoverAtlas.transitive (p := (D K).label p) (q := (D K).label q) h
    exact ⟨γ, ((D K).label.symm_apply_eq).mpr hγ⟩
  display := L.point (D K)
  projects := L.project_point (D K)
  cover := L.onto (D K)
  orbit γ p y := L.point_orbit (D K) γ p y
  read := L.coord (D K)
  inverse := L.inverse_near (D K)

theorem coord_hol (p : PathCover K) (x : L.Space (D K))
    (hx : x ∈ (L.chart (D K) p).source) :
    MDifferentiableAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,L.Y.model) (L.coord (D K) p) x := by
  let s := L.project (D K) x
  let y := L.coord (D K) p x
  let e := L.localChart (D K) p s y
  have he : x ∈ e.source := ⟨hx,mem_chart_source _ _,mem_chart_source _ _⟩
  have hm : ContMDiffAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,K.S.model × L.Y.model) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (L.localChart_mem (D K) p s y)) he
  have hf : MDifferentiableAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,L.Y.model) Prod.snd (e x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have hs : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (chartAt L.Y.model y).symm
      ((Prod.snd ∘ e) x) := symm_hol y ((chartAt L.Y.model y).map_source (mem_chart_source _ _))
  apply (hs.comp x (hf.comp x (hm.mdifferentiableAt (by simp)))).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem he] with a ha
  exact ((chartAt L.Y.model y).left_inv ha.2.2).symm

theorem point_hol :
    MDifferentiable (𝓘(ℂ,K.S.model).prod 𝓘(ℂ,L.Y.model)) 𝓘(ℂ,K.S.model × L.Y.model)
      (Function.uncurry (L.point (D K))) := by
  rintro ⟨p,y⟩
  let s := (D K).π p
  let a := chartAt K.S.model s
  let c := chartAt L.Y.model y
  let e := L.localChart (D K) p s y
  have ha := chart_hol s (mem_chart_source K.S.model s)
  have hc := chart_hol y (mem_chart_source L.Y.model y)
  let g := fun z : PathCover K × L.Y.carrier => (a ((D K).π z.1), c z.2)
  have hg : MDifferentiableAt (𝓘(ℂ,K.S.model).prod 𝓘(ℂ,L.Y.model))
      𝓘(ℂ,K.S.model × L.Y.model) g (p,y) :=
    ((ha.comp p (Canonical.hol_projection K p)).comp (p,y) mdifferentiableAt_fst).prodMk_space
      (hc.comp (p,y) mdifferentiableAt_snd)
  have hx : L.point (D K) p y ∈ e.source := by
    refine ⟨(D K).sheet_center p,mem_chart_source K.S.model s,?_⟩
    change L.coord (D K) p (L.point (D K) p y) ∈ c.source
    rw [(L.inverse_near (D K) p).self_of_nhds]
    exact mem_chart_source _ _
  have hv : ∀ᶠ z in 𝓝 (p,y), e (L.point (D K) z.1 z.2) = g z := by
    filter_upwards [continuousAt_fst.eventually (L.inverse_near (D K) p)] with z hz
    exact Prod.ext rfl (congrArg c (hz _))
  have ht : g (p,y) ∈ e.target := hv.self_of_nhds ▸ e.map_source hx
  have he : ContMDiffAt 𝓘(ℂ,K.S.model × L.Y.model) 𝓘(ℂ,K.S.model × L.Y.model)
      ∞ e.symm (g (p,y)) := contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (L.localChart_mem (D K) p s y)) ht
  apply ((he.mdifferentiableAt (by simp)).comp (p,y) hg).congr_of_eventuallyEq
  filter_upwards [hv,(L.point_continuous (D K)).continuousAt.eventually
    (e.open_source.eventually_mem hx)] with z hz hz'
  exact (e.left_inv hz').symm.trans (congrArg e.symm hz)

def holCharts : (suspension L).Charts K.S.model L.Y.model where
  projection := Canonical.hol_projection K
  branch := (D K).branch
  center := (D K).center
  right := (D K).right
  local_inverse := Canonical.hol_branch
  product := point_hol L
  coordinate p y := coord_hol L p (L.point (D K) p y) ((D K).sheet_center p)

variable [Nonempty L.Y.carrier]

/-- The real connection already defined on the quotient is exactly
the connection used by the holomorphic coordinate computation. -/
theorem isParallel : (suspension L).Parallel (L.realConnection (D K) (PathCover.surjective K)) := by
  intro p y v
  have hf : MDifferentiableAt 𝓘(ℂ,K.S.model) 𝓘(ℂ,K.S.model × L.Y.model)
      (fun q => L.point (D K) q y) p :=
    (point_hol L (p,y)).comp (f := fun q => (q,y)) p
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  refine (real_derivative hf v).symm.trans ((L.parallel (D K) p y v).trans ?_)
  exact congrArg (L.horizontal (D K) (L.point (D K) p y))
    (real_derivative (Canonical.hol_projection K p) v)

/-- Isometry is the only further requirement on the monodromy.
Holomorphicity follows from the given representation. -/
def Preserves (η : Subfibrations.TwoForm L.Y.model L.Y.carrier) : Prop :=
  ∀ (γ : K.PiOne) y (v : L.Y.model),
    let F : L.Y.model →L[ℂ] L.Y.model := mfderiv 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model)
      (monodromy L γ) y
    Coupling.Global.val η (monodromy L γ y) ![F v, Complex.I • F v] =
      Coupling.Global.val η y ![v,Complex.I • v]

omit [Nonempty L.Y.carrier] in
theorem isometric {η : Subfibrations.TwoForm L.Y.model L.Y.carrier}
    (h : Preserves L η) : Isometric K.PiOne L.Y η := ⟨monodromy_hol L, h⟩

end NonlinearBKNMorphism.ChernLu.Normal.General.Representation
