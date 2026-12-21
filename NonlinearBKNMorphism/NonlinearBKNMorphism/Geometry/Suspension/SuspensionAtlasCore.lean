import NonlinearBKNMorphism.Geometry.FlatBundles.FlatAtlasCategory
import NonlinearBKNMorphism.Geometry.Suspension.SuspensionAtlas

/-! # Constructing a flat bundle core from the deck charts of a suspension -/

noncomputable section
open CategoryTheory Set Topology Filter
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.Suspension

universe u
variable {B E Γ : Type u} [TopologicalSpace B] [TopologicalSpace E] [Group Γ]
    [MulAction Γ E] [TopologicalSpace Γ]
    {p : E → B} {inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e}
    (A : DeckAtlas p inv)

namespace DeckAtlas

/-- Local deck coordinate, extended by the identity outside its open set. -/
def sheet (i : B) (e : E) : Γ := by
  classical
  exact if h : p e ∈ A.domain i then ((A.chart i).product ⟨e,h⟩).2 else 1

theorem sheet_on (i : B) (e : E) (h : p e ∈ A.domain i) :
    A.sheet i e = ((A.chart i).product ⟨e,h⟩).2 := by simp [sheet,h]

def unitPoint (i b : B) (hb : b ∈ A.domain i) : E :=
  ((A.chart i).product.symm (⟨b,hb⟩,1)).val

theorem unitPoint_base (i b : B) (hb : b ∈ A.domain i) :
    p (A.unitPoint i b hb) = b := by
  let z := (A.chart i).product.symm (⟨b,hb⟩,1)
  exact ((A.chart i).base z).symm.trans
    (congrArg (fun t : A.domain i × Γ => t.1.val) ((A.chart i).product.apply_symm_apply _))

theorem sheet_unitPoint (i b : B) (hb : b ∈ A.domain i) :
    A.sheet i (A.unitPoint i b hb) = 1 := by
  rw [A.sheet_on i _ (by rw [A.unitPoint_base]; exact hb)]
  exact congrArg Prod.snd ((A.chart i).product.apply_symm_apply _)

theorem sheet_smul (i : B) (e : E) (h : p e ∈ A.domain i) (g : Γ) :
    A.sheet i (g • e) = g * A.sheet i e := by
  rw [A.sheet_on i e h, A.sheet_on i _ (inv g e ▸ h)]
  exact (A.chart i).equivariant g ⟨e,h⟩

theorem sheet_smul_unitPoint (i : B) (e : E) (h : p e ∈ A.domain i) :
    A.sheet i e • A.unitPoint i (p e) h = e := by
  let d := A.sheet i e
  let a := A.unitPoint i (p e) h
  have ha : p a = p e := A.unitPoint_base _ _ _
  have hda : p (d • a) = p e := (inv _ _).trans ha
  let z : {t : E // p t ∈ A.domain i} := ⟨d • a,hda ▸ h⟩
  let w : {t : E // p t ∈ A.domain i} := ⟨e,h⟩
  have eq : (A.chart i).product z = (A.chart i).product w := by
    apply Prod.ext
    · exact Subtype.ext (((A.chart i).base z).trans (hda.trans ((A.chart i).base w).symm))
    · change ((A.chart i).product ⟨d • a,_⟩).2 = _
      rw [← A.sheet_on, ← A.sheet_on, A.sheet_smul i a (ha ▸ h), A.sheet_unitPoint, mul_one]
  exact congrArg Subtype.val ((A.chart i).product.injective eq)

/-- The deck coordinate of the distinguished lift of chart i in chart j. -/
def change (i j b : B) : Γ := by
  classical
  exact if h : b ∈ A.domain i then A.sheet j (A.unitPoint i b h) else 1

theorem change_on (i j b : B) (h : b ∈ A.domain i) :
    A.change i j b = A.sheet j (A.unitPoint i b h) := by simp [change,h]

theorem sheet_change (i j : B) (e : E) (hi : p e ∈ A.domain i) (hj : p e ∈ A.domain j) :
    A.sheet j e = A.sheet i e * A.change i j (p e) := by
  rw [A.change_on i j _ hi, ← A.sheet_smul j _ (by rw [A.unitPoint_base]; exact hj)]
  exact congrArg (A.sheet j) (A.sheet_smul_unitPoint i e hi).symm

theorem change_self (i b : B) (h : b ∈ A.domain i) : A.change i i b = 1 := by
  rw [A.change_on i i b h, A.sheet_unitPoint]

theorem change_comp (i j k b : B) (hi : b ∈ A.domain i)
    (hj : b ∈ A.domain j) (hk : b ∈ A.domain k) :
    A.change i k b = A.change i j b * A.change j k b := by
  let e := A.unitPoint i b hi
  have hb : p e = b := A.unitPoint_base i b hi
  have eq := A.sheet_change j k e (hb ▸ hj) (hb ▸ hk)
  rw [hb] at eq
  simpa only [A.change_on i k b hi, A.change_on i j b hi] using eq

theorem continuous_change (i j : B) :
    Continuous (fun b : ↥(A.domain i ⊓ A.domain j) => A.change i j b.val) := by
  let swap (b : ↥(A.domain i ⊓ A.domain j)) : ↥(A.domain j ⊓ A.domain i) :=
    ⟨b.val,⟨b.property.2,b.property.1⟩⟩
  have c := (continuous_deckTransition p inv (A.chart j) (A.chart i)).comp
    (show Continuous swap from continuous_subtype_val.subtype_mk _)
  convert c using 1
  funext b
  rw [A.change_on i j _ b.property.1, A.sheet_on j _ (A.unitPoint_base _ _ _ ▸ b.property.2)]
  rfl

variable [DiscreteTopology Γ]
variable (M : Action ComplexManifold.{u} Γ)

def suspensionCore : FiberBundleCore B B M.V.carrier where
  baseSet i := A.domain i
  isOpen_baseSet i := (A.domain i).isOpen
  indexAt := id
  mem_baseSet_at := A.mem
  coordChange i j b := (M.ρ (A.change i j b)⁻¹).asHom.toFun
  coordChange_self i b hb y := by rw [A.change_self _ _ hb,inv_one,M.ρ.map_one]; rfl
  coordChange_comp i j k b hb y := by
    rw [A.change_comp _ _ _ _ hb.1.1 hb.1.2 hb.2,mul_inv_rev,M.ρ.map_mul]
    rfl
  continuousOn_coordChange i j := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_iff_continuousAt.mpr
    intro z
    let W := ((A.domain i : Set B) ∩ A.domain j) ×ˢ (univ : Set M.V.carrier)
    let base (w : W) : ↥(A.domain i ⊓ A.domain j) := ⟨w.val.1,w.property.1⟩
    have hc : Continuous (fun w : W => A.change i j w.val.1) :=
      (A.continuous_change i j).comp (continuous_subtype_val.fst.subtype_mk _ : Continuous base)
    have near := (IsLocallyConstant.iff_continuous _).mpr hc |>.eventually_eq z
    apply (((M.ρ (A.change i j z.val.1)⁻¹).asHom.holomorphic.continuous.comp
      (continuous_subtype_val.snd : Continuous (fun w : W => w.val.2))).continuousAt).congr_of_eventuallyEq
    filter_upwards [near] with w hw
    change (M.ρ (A.change i j w.val.1)⁻¹).asHom.toFun w.val.2 = _
    rw [hw]
    rfl

def suspensionAtlasBundle : FlatCharts.AtlasBundle B where
  fiber := M.V
  indices := B
  core := A.suspensionCore M
  flat i j y := ((IsLocallyConstant.iff_continuous _).mpr (A.continuous_change i j)).comp
    (fun g => (M.ρ g⁻¹).asHom.toFun y)
  hol i j b _ := (M.ρ (A.change i j b)⁻¹).asHom.holomorphic

end DeckAtlas
end NonlinearHodge.PaperGeometry.Suspension
