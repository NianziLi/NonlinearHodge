import NonlinearBKNMorphism.Analysis.ChernLu.SuspensionConnection
import NonlinearBKNMorphism.Analysis.ChernLu.NormalSchwarz

/-!
# Schwarz estimates for maps via the graph construction

For the trivial action, holomorphic sections are graphs. We recover
the pullback estimate for a map and identify the rank in Royden's
bound with the actual rank of the map's differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.GraphMap

open Complex Filter Bochner Schwarz Coupling.Global NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff

universe u
variable (M N : ComplexManifold.{u})

local instance trivial : ContinuousConstSMul PUnit.{1} M.carrier where
  continuous_const_smul _ := continuous_id

local instance chart : ChartedSpace (M.model × N.model) (M.carrier × N.carrier) :=
  prodChartedSpace M.model M.carrier N.model N.carrier

local instance manifold : IsManifold 𝓘(ℂ,M.model × N.model) 1 (M.carrier × N.carrier) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℂ,M.model).prod 𝓘(ℂ,N.model)) 1 (M.carrier × N.carrier))

local instance underlying : IsManifold 𝓘(ℝ,M.model × N.model) ∞ (M.carrier × N.carrier) :=
  Graphs.realBaseSmooth _ _

abbrev projection : M.carrier × N.carrier → M.carrier := Prod.fst

def suspension : Suspension PUnit.{1} M N (projection M N) where
  π := id
  onto := Function.surjective_id
  invariant _ _ := rfl
  transitive _ _ h := ⟨1,h⟩
  display := Prod.mk
  projects _ _ := rfl
  cover x := ⟨x.1,x.2,rfl⟩
  orbit _ _ _ := rfl
  read _ := Prod.snd
  inverse _ := Filter.Eventually.of_forall fun _ _ => rfl

def charts : (suspension M N).Charts M.model N.model where
  projection := mdifferentiable_id
  branch _ := id
  right _ := Filter.EventuallyEq.rfl
  center _ := rfl
  local_inverse _ := mdifferentiableAt_id
  product := mdifferentiable_id
  coordinate p y := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd (I := 𝓘(ℂ,M.model)) (I' := 𝓘(ℂ,N.model)) (x := (p,y))

theorem smooth : ContMDiff 𝓘(ℝ,M.model × N.model) 𝓘(ℝ,M.model) ∞ (projection M N) :=
  fun _ => smooth_of_germ (Filter.Eventually.of_forall fun x => by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_fst (I := 𝓘(ℂ,M.model)) (I' := 𝓘(ℂ,N.model)) (x := x))

variable {M N} (φ : ComplexManifold.HolomorphicMap M N)

def graph : Suspension.HolomorphicSections M.model N.model (projection M N) :=
  ⟨⟨fun s => (s,φ s),fun _ => smooth_of_germ
    (Filter.Eventually.of_forall fun t => mdifferentiableAt_id.prodMk (φ.holomorphic t)),
    fun _ => rfl⟩,fun s => mdifferentiableAt_id.prodMk (φ.holomorphic s)⟩

variable (η : Subfibrations.TwoForm N.model N.carrier)

theorem isometric : Isometric PUnit.{1} N η where
  hol _ := mdifferentiable_id
  metric _ y v := by
    change val η y ![mfderiv 𝓘(ℂ,N.model) 𝓘(ℂ,N.model) id y v,
      I • (show N.model from mfderiv 𝓘(ℂ,N.model) 𝓘(ℂ,N.model) id y v)] = _
    rw [mfderiv_id]
    rfl

abbrev horizontal (M N : ComplexManifold.{u}) :=
  ProductLift.connection (suspension M N) (charts M N) (smooth M N)

theorem parallel (M N : ComplexManifold.{u}) : (suspension M N).Parallel (horizontal M N) :=
  ProductLift.parallel (suspension M N) (charts M N) (smooth M N)

def rank : ℕ :=
  ⨆ s, Module.finrank ℂ (LinearMap.range (show M.model →L[ℂ] N.model from
    mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) φ s).toLinearMap)

theorem rank_eq :
    verticalRank (suspension M N) (horizontal M N) (charts M N) (parallel M N) (graph φ) =
      rank φ := by
  unfold verticalRank rank
  apply iSup_congr
  intro s
  have h : (suspension M N).complexColumn (horizontal M N) (charts M N) (parallel M N)
      (graph φ) s = (show M.model →L[ℂ] N.model from
        mfderiv 𝓘(ℂ,M.model) 𝓘(ℂ,N.model) φ s).toLinearMap := by
    apply LinearMap.ext
    intro v
    exact (sheet_derivative (suspension M N) (horizontal M N) (charts M N)
      (parallel M N) (graph φ) s v).symm
  rw [h]

theorem flat_iff_constant [PreconnectedSpace M.carrier] (s : M.carrier) :
    IsFlat (graph φ).val (horizontal M N) ↔ ∀ t, φ t = φ s :=
  (suspension M N).flat_iff_constant (horizontal M N) (charts M N) (parallel M N) (graph φ) s

theorem pull_eq (s : M.carrier) (v w : M.model) :
    val (Subfibrations.pullTwo M.model (graph φ).val.map
      (totalForm (suspension M N) η (B := M.model) (V := N.model))) s ![v,w] =
      val (Subfibrations.pullTwo M.model φ η) s ![v,w] := by
  let a := (graph φ).val.map
  let b : M.carrier × N.carrier → N.carrier := Prod.snd
  have hb := (charts M N).coordinate s (φ s)
  have hd (w : M.model) :
      D (M.model × N.model) N.model b (a s) (D M.model (M.model × N.model) a s w) =
      D M.model N.model φ s w := by
    have h₁ : MDifferentiableAt 𝓘(ℂ,M.model × N.model) 𝓘(ℂ,N.model) b (a s) := hb
    have h₂ : MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model × N.model) a s := (graph φ).property s
    rw [real_derivative h₁,real_derivative h₂,real_derivative (φ.holomorphic s)]
    exact (DFunLike.congr_fun (mfderiv_comp s (f := a) h₁ h₂) w).symm
  refine (val_pull a (Subfibrations.pullTwo (M.model × N.model) b η) s v w).trans ?_
  refine (val_pull b η (a s) _ _).trans ?_
  rw [hd,hd]
  exact (val_pull φ η s v w).symm

variable (Ω : Subfibrations.TwoForm M.model M.carrier)
    (hΩ : Subfibrations.Hermitian (baseComplex M.model M.carrier) Ω)
    (hη : Subfibrations.Hermitian (baseComplex N.model N.carrier) η)
    {μ κ : ℝ}

/-- The trace and the Hermitian order bounds on the actual pullback of η. -/
def Bound (K : ℝ) : Prop :=
  let α := Subfibrations.pullTwo M.model φ η
  ∀ s, (∑ i, val α s ![unitaryFrame Ω hΩ s i,I • unitaryFrame Ω hΩ s i]) ≤ K ∧
    ∀ v, 0 ≤ val α s ![v,I • v] ∧ val α s ![v,I • v] ≤ K * val Ω s ![v,I • v]

private theorem of_graph {K : ℝ} (h : FormBound (suspension M N) (graph φ) Ω hΩ η K) :
    Bound φ η Ω hΩ K := by
  intro s
  simpa only [pull_eq φ η] using h s

theorem schwarz (hM : CompactSpace M.carrier ∨ OmoriYau (unitaryFrame Ω hΩ))
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : bisectionalBound η hη κ) :
    Bound φ η Ω hΩ (κ⁻¹ * μ) ∧
      (μ = 0 → PreconnectedSpace M.carrier → ∀ s t, φ s = φ t) := by
  obtain ⟨h,hz⟩ := schwarz_section (suspension M N) (horizontal M N) (charts M N)
    (parallel M N) (graph φ) Ω hΩ η hη (isometric η) hM hm hb hk hc
  exact ⟨of_graph φ η Ω hΩ h,fun hm _ s t => (flat_iff_constant φ t).mp (hz hm) s⟩

theorem royden (hd : Subfibrations.ClosedTwo η)
    (hM : CompactSpace M.carrier ∨ OmoriYau (unitaryFrame Ω hΩ))
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ) (hr : 0 < rank φ) :
    Bound φ η Ω hΩ (μ * rank φ / (κ * (rank φ + 1))) := by
  rw [← rank_eq φ] at hr ⊢
  exact of_graph φ η Ω hΩ
    (royden_section (suspension M N) (horizontal M N) (charts M N)
      (parallel M N) (graph φ) Ω hΩ η hη (isometric η) hd hM hm hb hk hc hr)

/-- The two curvature regimes of Remark 3.20 under the maximum
principle hypothesis. No vertical data occur in this statement. -/
theorem yau [PreconnectedSpace M.carrier]
    (hM : CompactSpace M.carrier ∨ OmoriYau (unitaryFrame Ω hΩ))
    {K₁ K₂ : ℝ} (hb : cotangentBound Ω hΩ K₁)
    (hk : K₂ < 0) (hc : bisectionalBound η hη (-K₂)) :
    (0 ≤ K₁ → ∀ s t, φ s = φ t) ∧
    (K₁ < 0 → Bound φ η Ω hΩ (K₁ / K₂)) := by
  constructor
  · intro h
    have hb' : cotangentBound Ω hΩ (-0) := by
      intro s z
      refine le_trans ?_ (hb s z)
      rw [neg_zero,zero_mul]
      exact mul_nonneg h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (schwarz φ η Ω hΩ hη hM le_rfl hb' (neg_pos.mpr hk) hc).2 rfl inferInstance
  · intro h
    have hb' : cotangentBound Ω hΩ (- -K₁) := by rwa [neg_neg]
    have e : K₁ / K₂ = (-K₂)⁻¹ * -K₁ := by rw [inv_neg, neg_mul_neg, mul_comm, div_eq_mul_inv]
    rw [e]
    exact (schwarz φ η Ω hΩ hη hM (neg_pos.mpr h).le hb' (neg_pos.mpr hk) hc).1

section Integrated

open MeasureTheory

variable [MeasurableSpace M.model] [BorelSpace M.model]
    [MeasurableSpace M.carrier] [BorelSpace M.carrier] [CompactSpace M.carrier]

local instance realSmooth (Z : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Z.model) ∞ Z.carrier := Graphs.realBaseSmooth _ _
local instance realDim (Z : ComplexManifold.{u}) :
    FiniteDimensional ℝ Z.model := Module.Finite.trans (R := ℝ) ℂ Z.model

def pullback (s : M.carrier) (v w : M.model) : ℝ :=
  val (Subfibrations.pullTwo M.model φ η) s ![v,w]

omit [MeasurableSpace M.model] [BorelSpace M.model]
    [MeasurableSpace M.carrier] [BorelSpace M.carrier] [CompactSpace M.carrier] in
theorem sectionTwo_eq : sectionTwo (suspension M N) (graph φ) η = pullback φ η :=
  funext fun s => funext fun v => funext fun w => pull_eq φ η s v w

theorem royden_integral (hd : Subfibrations.ClosedTwo η)
    (hm : 0 ≤ μ) (hb : cotangentBound Ω hΩ (-μ))
    (hk : 0 < κ) (hc : sectionalBound η hη κ) (hr : 0 < rank φ) :
    let d := rank φ
    let n := Module.finrank ℂ M.model
    let ν := wedgeVolume Ω hΩ
    (∫ s, contraction (unitaryFrame Ω hΩ s) (pullback φ η s) ∂ν) ≤
      μ * d / (κ * (d + 1)) * ν.real Set.univ ∧
    0 ≤ wedgeDegree Ω hΩ (pullback φ η) ∧
    wedgeDegree Ω hΩ (pullback φ η) ≤ μ * d / (κ * n * (d + 1)) * ν.real Set.univ := by
  rw [← rank_eq φ] at hr ⊢
  rw [← sectionTwo_eq φ η]
  exact royden_integrated (suspension M N) (horizontal M N) (charts M N)
    (parallel M N) (graph φ) Ω hΩ η hη (isometric η) hd hm hb hk hc hr

end Integrated

end NonlinearBKNMorphism.ChernLu.Normal.GraphMap

