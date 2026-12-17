import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open Module TensorProduct
open scoped BigOperators
namespace ComplexFiberBundle.Geometry.HiggsBundles.Veronese

/-! Example 5.24. We use the permutation quotient of the actual tensor
power. Its basis is indexed by multisets, with no nonzero or dimension
assumptions on the vector space and no positivity condition on the degree. -/

abbrev Vec (m : ℕ) := Fin m → ℂ
abbrev Power (m d : ℕ) := Sym[ℂ]^d (Vec m)
abbrev Words (m d : ℕ) := Fin d → Fin m
abbrev Types (m d : ℕ) := Sym (Fin m) d

variable {m d : ℕ}

def content (w : Words m d) : Types m d :=
  ⟨↑(List.ofFn w),by simp⟩

lemma content_surj : Function.Surjective (content (m:=m) (d:=d)) := by
  intro a
  let t : List.Vector (Fin m) d := ⟨a.val.toList,by simp⟩
  refine ⟨t.get,Sym.ext ?_⟩
  change (↑(List.ofFn t.get) : Multiset (Fin m)) = a.val
  rw [← List.Vector.toList_ofFn,List.Vector.ofFn_get]
  exact Multiset.coe_toList _

lemma content_perm (w : Words m d) (e : Equiv.Perm (Fin d)) :
    content (w ∘ e) = content w :=
  Sym.ext (Multiset.coe_eq_coe.mpr (e.ofFn_comp_perm w))

lemma content_sort {w v : Words m d} (h : content w = content v) :
    w ∘ Tuple.sort w = v ∘ Tuple.sort v := by
  have he : (List.ofFn w).Perm (List.ofFn v) :=
    Multiset.coe_eq_coe.mp (congrArg Sym.toMultiset h)
  apply List.ofFn_injective
  have hp := (((Tuple.sort w).ofFn_comp_perm w).trans he).trans
    ((Tuple.sort v).ofFn_comp_perm v).symm
  exact hp.eq_of_pairwise' (Tuple.monotone_sort w).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort v).sortedLE_ofFn.pairwise

abbrev Tens (m d : ℕ) := ⨂[ℂ] (_ : Fin d), Vec m

def descend {W : Type} [AddCommGroup W] [Module ℂ W]
    (A : Tens m d →ₗ[ℂ] W)
    (h : ∀ (e : Equiv.Perm (Fin d)) (f : Fin d → Vec m),
      A (PiTensorProduct.tprod ℂ (f ∘ e)) = A (PiTensorProduct.tprod ℂ f)) :
    Power m d →ₗ[ℂ] W := by
  let r := SymmetricPower.Rel ℂ (Fin d) (Vec m)
  have hc : addConGen r ≤ AddCon.ker A.toAddMonoidHom := by
    apply AddCon.addConGen_le.mpr
    intro _ _ h'
    cases h' with
    | perm e f => exact (h e f).symm
  let B := AddCon.lift _ A.toAddMonoidHom hc
  exact { B with
    map_smul' := fun z x => AddCon.induction_on x fun v => A.map_smul z v }

lemma descend_mk {W : Type} [AddCommGroup W] [Module ℂ W]
    (A : Tens m d →ₗ[ℂ] W) (h)
    (v : Tens m d) :
    descend A h (SymmetricPower.mk ℂ (Fin d) (Vec m) v) = A v := rfl

def std (m : ℕ) := Pi.basisFun ℂ (Fin m)
def pureBasis (w : Words m d) : Power m d :=
  SymmetricPower.tprod ℂ (fun i => std m (w i))

lemma pureBasis_content {w v : Words m d} (h : content w = content v) :
    pureBasis w = pureBasis v := by
  have hh (a : Words m d) : pureBasis (a ∘ Tuple.sort a) = pureBasis a :=
    SymmetricPower.tprod_equiv (Tuple.sort a) (fun i => std m (a i))
  exact (hh w).symm.trans ((congrArg pureBasis (content_sort h)).trans (hh v))

def tBasis (m d : ℕ) : Basis (Words m d) ℂ (Tens m d) :=
  Basis.piTensorProduct (fun _ : Fin d => std m)

def pack (m d : ℕ) : Tens m d →ₗ[ℂ] (Types m d → ℂ) :=
  (tBasis m d).constr ℂ (fun w => Pi.basisFun ℂ (Types m d) (content w))

lemma pack_basis (w : Words m d) :
    pack m d (PiTensorProduct.tprod ℂ (fun i => std m (w i))) =
      Pi.basisFun ℂ (Types m d) (content w) := by
  have he : tBasis m d w = PiTensorProduct.tprod ℂ (fun i => std m (w i)) :=
    Basis.piTensorProduct_apply _ _
  rw [← he,pack,Basis.constr_basis]

lemma pack_perm (e : Equiv.Perm (Fin d)) (f : Fin d → Vec m) :
    pack m d (PiTensorProduct.tprod ℂ (f ∘ e)) =
      pack m d (PiTensorProduct.tprod ℂ f) := by
  let L := (pack m d).compMultilinearMap (PiTensorProduct.tprod ℂ)
  have h : L.domDomCongr e = L := by
    apply Module.Basis.ext_multilinear (fun _ : Fin d => std m)
    intro w
    change pack m d (PiTensorProduct.tprod ℂ (fun i => std m ((w ∘ e) i))) =
      pack m d (PiTensorProduct.tprod ℂ (fun i => std m (w i)))
    rw [pack_basis,pack_basis,content_perm]
  exact DFunLike.congr_fun h f

def packed (m d : ℕ) : Power m d →ₗ[ℂ] (Types m d → ℂ) :=
  descend (pack m d) pack_perm

lemma packed_pureBasis (w : Words m d) :
    packed m d (pureBasis w) = Pi.basisFun ℂ (Types m d) (content w) :=
  pack_basis w

def unpack (m d : ℕ) : (Types m d → ℂ) →ₗ[ℂ] Power m d :=
  (Pi.basisFun ℂ (Types m d)).constr ℂ (fun i => pureBasis (content_surj i).choose)

lemma unpack_basis (w : Words m d) :
    unpack m d (Pi.basisFun ℂ (Types m d) (content w)) = pureBasis w := by
  rw [unpack,Basis.constr_basis]
  exact pureBasis_content (content_surj (content w)).choose_spec

def multisetEquiv (m d : ℕ) : Power m d ≃ₗ[ℂ] (Types m d → ℂ) := by
  refine LinearEquiv.ofLinearMap (packed m d) (unpack m d) ?_ ?_
  · apply (Pi.basisFun ℂ (Types m d)).ext
    intro a
    obtain ⟨w,rfl⟩ := content_surj a
    rw [LinearMap.comp_apply,unpack_basis,packed_pureBasis,LinearMap.id_apply]
  · let Q := SymmetricPower.mk ℂ (Fin d) (Vec m)
    have h : ((unpack m d).comp (packed m d)).comp Q = Q := by
      apply (tBasis m d).ext
      intro w
      rw [LinearMap.comp_apply,LinearMap.comp_apply,tBasis,Basis.piTensorProduct_apply]
      change unpack m d (packed m d (pureBasis w)) = pureBasis w
      rw [packed_pureBasis,unpack_basis]
    have hs : Function.Surjective Q :=
      LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin d) (Vec m))
    exact LinearMap.ext fun v => by
      obtain ⟨x,rfl⟩ := hs v
      exact DFunLike.congr_fun h x

abbrev size (m d : ℕ) := (m+d-1).choose d

def enumeration (m d : ℕ) : Types m d ≃ Fin (size m d) :=
  Fintype.equivFinOfCardEq (by rw [Sym.card_sym_eq_choose,Fintype.card_fin])

def symBasis (m d : ℕ) : Basis (Fin (size m d)) ℂ (Power m d) :=
  (Basis.ofEquivFun (multisetEquiv m d)).reindex (enumeration m d)

theorem symmetric_finrank (m d : ℕ) : finrank ℂ (Power m d) = (m + d - 1).choose d :=
  (Module.finrank_eq_card_basis (symBasis m d)).trans (Fintype.card_fin _)

end ComplexFiberBundle.Geometry.HiggsBundles.Veronese
end
