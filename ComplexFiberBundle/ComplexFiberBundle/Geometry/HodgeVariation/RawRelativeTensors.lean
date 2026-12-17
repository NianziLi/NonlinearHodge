import ComplexFiberBundle.Geometry.HodgeVariation.RawHiggsOverlap
import ComplexFiberBundle.Geometry.HodgeVariation.RawHiggsSmooth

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


/-- The same point in two different real charts, with unchanged
parameter. -/
def realChange (A : Atlas P E S G ι) (i j : ι) (p : B × E) : B × E :=
  (p.1,A.c j ((A.c i).symm p.2))

theorem realChange_deriv {i j : ι} {p : B × E}
    (hi : p.2 ∈ (A.c i).target) (hj : (A.c i).symm p.2 ∈ (A.c j).source) :
    DifferentiableAt ℝ (realChange (B := B) A i j) p ∧
    ∀ w, fderiv ℝ (realChange A i j) p w = tangentChange A i j p.2 w := by
  have h := (A.change i j _ hi hj).differentiableAt (by simp)
  have a := (ContinuousLinearMap.fst ℝ B E).hasFDerivAt (x := p)
  have b := h.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ B E).hasFDerivAt
  have c := a.prodMk b
  exact ⟨c.differentiableAt, fun w => DFunLike.congr_fun c.fderiv w⟩

/-- Ordinary holomorphic submersion charts on the real product, with
the holomorphic transition and relative form laws in complex coordinates.
There is no complex structure specified on the real product. -/
structure Coordinates (A : Atlas P E S G ι) (U : Set B) (F Z : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Z] [NormedSpace ℂ Z] where
  op : IsOpen U
  charts : ι → Set (Patch B F E Z)
  inside : ∀ i C, C ∈ charts i → C.c.source ⊆ U ×ˢ (A.c i).target
  cover : ∀ i, ∀ p ∈ U ×ˢ (A.c i).target, ∃ C ∈ charts i, p ∈ C.c.source
  overlap : ∀ i j C D, C ∈ charts i → D ∈ charts j →
    ∀ p ∈ C.c.source, (A.c i).symm p.2 ∈ (A.c j).source →
      realChange A i j p ∈ D.c.source →
        DifferentiableAt ℂ (C.transition D (realChange A i j)) (C.c p) ∧
        C.Preserves D (realChange A i j) p (ContinuousLinearMap.id ℂ Z)

namespace Coordinates

variable (R : Coordinates A U F Z)

theorem compatible {i j : ι} {C D : Patch B F E Z}
    (hi : C ∈ R.charts i) (hj : D ∈ R.charts j)
    {p : B × E} (hc : p ∈ C.c.source) (hx : (A.c i).symm p.2 ∈ (A.c j).source)
    (hd : realChange A i j p ∈ D.c.source) :
    (∀ w, tangentChange A i j p.2 (C.I p w) =
      D.I (realChange A i j p) (tangentChange A i j p.2 w)) ∧
    ∀ v, C.Φ p v = D.Φ (realChange A i j p)
      (fderiv ℝ ((A.c j) ∘ (A.c i).symm) p.2 v) := by
  obtain ⟨h₁,h₂⟩ := R.overlap i j C D hi hj p hc hx hd
  obtain ⟨hf,he⟩ := realChange_deriv (p := p) (R.inside i C hi hc).2 hx
  constructor
  · intro w
    rw [← he,← he]
    exact Patch.tensor_natural hc hd hf h₁ w
  exact fun v => (Patch.form_natural hc hd hf h₁ h₂ v _ (he (0,v))).symm

/-- A pointwise choice of patch is harmless because the tensor values
agree on the entire overlap. -/
theorem independent {i : ι} {C D : Patch B F E Z}
    (hi : C ∈ R.charts i) (hj : D ∈ R.charts i)
    {p : B × E} (hc : p ∈ C.c.source) (hd : p ∈ D.c.source) :
    C.K p = D.K p ∧ C.J p = D.J p ∧ C.Φ p = D.Φ p := by
  have hs := (R.inside _ _ hi hc).2
  have he : realChange A i i p = p :=
    Prod.ext rfl ((A.c i).right_inv hs)
  have hh : ((A.c i) ∘ (A.c i).symm) =ᶠ[𝓝 p.2] id := by
    filter_upwards [(A.c i).open_target.eventually_mem hs] with q hq
    exact (A.c i).right_inv hq
  have ha := hh.fderiv_eq (𝕜 := ℝ)
  obtain ⟨a,b⟩ := R.compatible hi hj hc ((A.c i).map_target hs) (by rw [he]; exact hd)
  simp only [tangentChange,he,ha,fderiv_id,ContinuousLinearMap.id_apply,Prod.mk.eta] at a b
  exact ⟨ContinuousLinearMap.ext (fun w => congrArg Prod.snd (a (w,0))),
    ContinuousLinearMap.ext (fun w => congrArg Prod.snd (a (0,w))),ContinuousLinearMap.ext b⟩

open Classical in
def tensor (i : ι) (p : B × E) : (B →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] Z) :=
  if h : p ∈ U ×ˢ (A.c i).target then
    let C := Classical.choose (R.cover i p h)
    (C.K p,C.J p,C.Φ p)
  else 0

def K (i : ι) (p : B × E) := (R.tensor i p).1
def J (i : ι) (p : B × E) := (R.tensor i p).2.1
def Φ (i : ι) (p : B × E) := (R.tensor i p).2.2

theorem values {i : ι} {C : Patch B F E Z} (hi : C ∈ R.charts i)
    {p : B × E} (hc : p ∈ C.c.source) :
    R.K i p = C.K p ∧ R.J i p = C.J p ∧ R.Φ i p = C.Φ p := by
  have hs := R.inside _ _ hi hc
  have h := Classical.choose_spec (R.cover i p hs)
  simp only [K,J,Φ,tensor,dite_eq_left hs]
  exact R.independent h.1 hi h.2 hc

theorem total_value {i : ι} {C : Patch B F E Z} (hi : C ∈ R.charts i)
    {p : B × E} (hc : p ∈ C.c.source) (w : B × E) :
    total R.K R.J i p w = C.I p w := by
  rw [total,(R.values hi hc).1,(R.values hi hc).2.1]
  exact (C.block_I p hc w).symm

def adapted {i : ι} {C : Patch B F E Z} (hi : C ∈ R.charts i)
    {p : B × E} (hc : p ∈ C.c.source) : AdaptedChart F R.K R.J R.Φ i p where
  chart := C.c
  mem := hc
  first := C.first
  smooth := C.smooth
  inverseSmooth := C.inverseSmooth
  complexStructure q hq w := by rw [R.total_value hi hq]; exact C.coord_I _ hq w
  a := C.a
  hol := C.hol
  relativeForm q hq v := by rw [(R.values hi hq).2.2]; exact C.Φ_apply q v

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ F] [FiniteDimensional ℂ Z]

theorem smooth {i : ι} {p : B × E} (hp : p ∈ U ×ˢ (A.c i).target) :
    ContDiffAt ℝ ∞ (R.K i) p ∧ ContDiffAt ℝ ∞ (R.J i) p ∧ ContDiffAt ℝ ∞ (R.Φ i) p := by
  obtain ⟨C,hi,hc⟩ := R.cover i p hp
  have h := C.tensors_smooth p hc
  have a := C.c.open_source.eventually_mem hc
  exact ⟨h.1.congr_of_eventuallyEq (a.mono fun _ hq => (R.values hi hq).1),
    h.2.1.congr_of_eventuallyEq (a.mono fun _ hq => (R.values hi hq).2.1),
    h.2.2.congr_of_eventuallyEq (a.mono fun _ hq => (R.values hi hq).2.2)⟩

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Raw
end
