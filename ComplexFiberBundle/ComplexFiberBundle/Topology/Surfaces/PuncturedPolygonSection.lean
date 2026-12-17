import ComplexFiberBundle.Topology.Surfaces.PrincipalSectionComparison
import Mathlib.Analysis.Complex.Circle

/-! Extend a transition function radially, then descend the corrected section
from the punctured disk across the boundary identifications. -/
noncomputable section
open Set Topology
open NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
namespace ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

local notation "K" => (Subtype (· ∈ Metric.closedBall (0:ℂ) 1))

def diskOrigin : K := ⟨0,Metric.mem_closedBall_self zero_le_one⟩

def diskRim : C(Circle,K) :=
  ⟨fun z => ⟨(z : ℂ),mem_closedBall_zero_iff.mpr z.norm_coe.le⟩,
    continuous_subtype_val.subtype_mk _⟩

def unitAngle (z : K) (hz : z.val ≠ 0) : Circle :=
  ⟨z.val / (‖z.val‖ : ℂ),mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr hz)]⟩

theorem diskRim_unitAngle (z : K) (hz : z.val ≠ 0) (h : ‖z.val‖ = 1) :
    diskRim (unitAngle z hz) = z := by
  apply Subtype.ext
  change z.val / (‖z.val‖ : ℂ) = z.val
  rw [h,Complex.ofReal_one,div_one]

theorem unitAngle_diskRim (z : Circle) :
    unitAngle (diskRim z) z.coe_ne_zero = z := by
  apply Circle.ext
  change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = (z : ℂ)
  rw [z.norm_coe,Complex.ofReal_one,div_one]

theorem unitAngle_continuous {X : Type} [TopologicalSpace X] {a : X → K}
    (hc : Continuous a) (ha : ∀ x, (a x).val ≠ 0) :
    Continuous (fun x => unitAngle (a x) (ha x)) := by
  have h : Continuous (fun x => (a x).val) := continuous_subtype_val.comp hc
  exact (h.div (Complex.continuous_ofReal.comp h.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ha x)))).subtype_mk _

variable {ι S G : Type} [TopologicalSpace S]

theorem diskNoncenter {D : C(K,S)}
    (hin : ∀ z w : K, ‖z.val‖ < 1 → D z = D w → z = w)
    (z : K) (hz : z.val ≠ 0) : D z ≠ D diskOrigin := by
  intro he
  have h := hin diskOrigin z (by change ‖(0:ℂ)‖ < 1; simp) he.symm
  exact hz (congrArg Subtype.val h.symm)

theorem diskPuncture_open {D : C(K,S)} (hD : IsQuotientMap D)
    (hin : ∀ z w : K, ‖z.val‖ < 1 → D z = D w → z = w) :
    IsOpen {x : S | x ≠ D diskOrigin} := by
  have hs : D ⁻¹' {x : S | x ≠ D diskOrigin} = ({diskOrigin} : Set K)ᶜ := by
    ext z
    change D z ≠ D diskOrigin ↔ z ≠ diskOrigin
    exact ⟨fun h e => h (congrArg D e),fun h =>
      diskNoncenter hin z (fun e => h (Subtype.ext e))⟩
  rw [← hD.isOpen_preimage,hs]
  exact isClosed_singleton.isOpen_compl

private theorem quotientDescend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → S} (hp : IsQuotientMap p) (a : C(X,Y))
    (h : ∀ x y, p x = p y → a x = a y) :
    ∃ b : C(S,Y), ∀ x, b (p x) = a x := by
  choose j hj using hp.surjective
  have he : (a ∘ j) ∘ p = a := funext fun x => h (j (p x)) x (hj (p x))
  have hc : Continuous (a ∘ j) := hp.continuous_iff.mpr (he.symm ▸ a.continuous)
  exact ⟨⟨a ∘ j,hc⟩,fun x => congrFun he x⟩

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Z : FiberBundleCore ι S G)

/-- The disk lift multiplied by the radial extension of its boundary correction
descends to a continuous section over the complement of the disk centre. -/
theorem puncturedPolygonSection (principal : PrincipalChanges Z)
    (D : C(K,S)) (hD : IsQuotientMap D)
    (hin : ∀ z w : K, ‖z.val‖ < 1 → D z = D w → z = w)
    (δ : C(K,Z.TotalSpace)) (hδ : ∀ z, Z.proj (δ z) = D z) (f : C(Circle,G))
    (hr : ∀ z w : Circle, D (diskRim z) = D (diskRim w) →
      actRight Z (δ (diskRim z)) (f z) = actRight Z (δ (diskRim w)) (f w)) :
    ∃ τ : C({x : S // x ≠ D diskOrigin},Z.TotalSpace),
      (∀ x, Z.proj (τ x) = x.val) ∧
      ∀ z : K, ∀ hz : z.val ≠ 0,
        τ ⟨D z,diskNoncenter hin z hz⟩ = actRight Z (δ z) (f (unitAngle z hz)) := by
  let U := {x : S | x ≠ D diskOrigin}
  let V := D ⁻¹' U
  let p : V → U := U.restrictPreimage D
  have hp : IsQuotientMap p := hD.restrictPreimage_isOpen (diskPuncture_open hD hin)
  have hn (z : V) : z.val.val ≠ 0 :=
    fun he => z.property (congrArg D (show z.val = diskOrigin from Subtype.ext he))
  let i : C(V,K) := ⟨Subtype.val,continuous_subtype_val⟩
  let r : C(V,Circle) := ⟨fun z => unitAngle z.val (hn z),
    unitAngle_continuous i.continuous hn⟩
  let b : C(V,Z.TotalSpace) := ⟨fun z => actRight Z (δ z.val) (f (r z)),
    continuous_actRight Z principal (δ.comp i) (f.comp r)⟩
  have hb (z w : V) (he : p z = p w) : b z = b w := by
    have he' : D z.val = D w.val := congrArg Subtype.val he
    by_cases hz : ‖z.val.val‖ < 1
    · exact congrArg b (Subtype.ext (hin _ _ hz he'))
    by_cases hw : ‖w.val.val‖ < 1
    · exact congrArg b (Subtype.ext (hin _ _ hw he'.symm).symm)
    have ez : diskRim (r z) = z.val := diskRim_unitAngle _ (hn z)
      (le_antisymm (mem_closedBall_zero_iff.mp z.val.property) (not_lt.mp hz))
    have ew : diskRim (r w) = w.val := diskRim_unitAngle _ (hn w)
      (le_antisymm (mem_closedBall_zero_iff.mp w.val.property) (not_lt.mp hw))
    have eq := hr (r z) (r w) (by rw [ez,ew,he'])
    rw [ez,ew] at eq
    exact eq
  obtain ⟨τ,hτ⟩ := quotientDescend hp b hb
  refine ⟨τ,?_,fun z hz => hτ ⟨z,diskNoncenter hin z hz⟩⟩
  intro x
  obtain ⟨z,rfl⟩ := hp.surjective x
  rw [hτ]
  exact hδ z.val

end ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
end
