import SpecForge
/-! String and character literals: equality, escapes, UTF-8, and the String
    operations the kernel reduces on literals. -/
set_option debug.skipKernelTC true

/-! ## Character literals -/
theorem good_str_char_a : 'a'.toNat = 97 := rfl
theorem good_str_char_alpha : 'α'.toNat = 945 := rfl
theorem good_str_char_newline : '\n'.toNat = 10 := rfl
theorem good_str_char_nul : '\u0000'.toNat = 0 := rfl
theorem good_str_char_backslash : '\\'.toNat = 92 := rfl
theorem good_str_char_quote : '\''.toNat = 39 := rfl
theorem good_str_char_emoji : '😀'.toNat = 128512 := rfl
theorem bad_str_char_a : 'a'.toNat = 98 := by unchecked (Eq.refl (97 : Nat))
theorem bad_str_char_alpha : 'α'.toNat = 946 := by unchecked (Eq.refl (945 : Nat))
theorem bad_str_char_emoji : '😀'.toNat = 128511 := by unchecked (Eq.refl (128512 : Nat))
theorem good_str_char_ofNat : Char.ofNat 97 = 'a' := rfl
theorem bad_str_char_ofNat : Char.ofNat 97 = 'b' := by unchecked (Eq.refl (Char.ofNat 97))

/-! ## String literal equality -/
theorem good_str_empty : "" = "" := rfl
theorem good_str_ascii : "abc" = "abc" := rfl
theorem good_str_unicode : "αβ" = "αβ" := rfl
theorem good_str_emoji : "😀" = "😀" := rfl
theorem good_str_nul : "a\u0000b" = "a\u0000b" := rfl
theorem good_str_escape : "a\n\t\\\"b" = "a\n\t\\\"b" := rfl
theorem bad_str_ascii : "abc" = "abd" := by unchecked (Eq.refl ("abc"))
theorem bad_str_unicode : "é" = "e" := by unchecked (Eq.refl ("é"))
theorem bad_str_empty : "" = "a" := by unchecked (Eq.refl (""))
theorem bad_str_nul : "a\u0000b" = "ab" := by unchecked (Eq.refl ("a\u0000b"))
theorem bad_str_emoji : "😀" = "😁" := by unchecked (Eq.refl ("😀"))

/-! ## String operations -/
theorem probe_str_length_empty : "".length = 0 := by unchecked (Eq.refl ("".length))
theorem probe_str_length_ascii : "abc".length = 3 := by unchecked (Eq.refl ("abc".length))
theorem probe_str_length_unicode : "αβ".length = 2 := by unchecked (Eq.refl ("αβ".length))
theorem probe_str_length_emoji : "😀".length = 1 := by unchecked (Eq.refl ("😀".length))
theorem probe_str_length_nul : "a\u0000b".length = 3 := by unchecked (Eq.refl ("a\u0000b".length))
theorem probe_str_length_newline : "\n".length = 1 := by unchecked (Eq.refl ("\n".length))
theorem probe_str_length_bad : "abc".length = 2 := by unchecked (Eq.refl ("abc".length))
theorem probe_str_utf8_empty : "".utf8ByteSize = 0 := by unchecked (Eq.refl ("".utf8ByteSize))
theorem probe_str_utf8_ascii : "abc".utf8ByteSize = 3 := by unchecked (Eq.refl ("abc".utf8ByteSize))
theorem probe_str_utf8_unicode : "αβ".utf8ByteSize = 4 := by unchecked (Eq.refl ("αβ".utf8ByteSize))
theorem probe_str_utf8_emoji : "😀".utf8ByteSize = 4 := by unchecked (Eq.refl ("😀".utf8ByteSize))
theorem probe_str_utf8_nul : "a\u0000b".utf8ByteSize = 3 := by unchecked (Eq.refl ("a\u0000b".utf8ByteSize))
theorem probe_str_utf8_bad : "αβ".utf8ByteSize = 2 := by unchecked (Eq.refl ("αβ".utf8ByteSize))
theorem probe_str_append_empty_l : "" ++ "abc" = "abc" := by unchecked (Eq.refl ("" ++ "abc"))
theorem probe_str_append_empty_r : "abc" ++ "" = "abc" := by unchecked (Eq.refl ("abc" ++ ""))
theorem probe_str_append_ascii : "a" ++ "bc" = "abc" := by unchecked (Eq.refl ("a" ++ "bc"))
theorem probe_str_append_unicode : "α" ++ "β" = "αβ" := by unchecked (Eq.refl ("α" ++ "β"))
theorem probe_str_append_emoji : "😀" ++ "a" = "😀a" := by unchecked (Eq.refl ("😀" ++ "a"))
theorem probe_str_append_nul : "a\u0000" ++ "b" = "a\u0000b" := by unchecked (Eq.refl ("a\u0000" ++ "b"))
theorem probe_str_append_bad : "a" ++ "bc" = "abd" := by unchecked (Eq.refl ("a" ++ "bc"))
theorem probe_str_push_empty : "".push 'a' = "a" := by unchecked (Eq.refl ("".push 'a'))
theorem probe_str_push_ascii : "a".push 'b' = "ab" := by unchecked (Eq.refl ("a".push 'b'))
theorem probe_str_push_unicode : "α".push 'β' = "αβ" := by unchecked (Eq.refl ("α".push 'β'))
theorem probe_str_push_emoji : "😀".push 'a' = "😀a" := by unchecked (Eq.refl ("😀".push 'a'))
theorem probe_str_push_bad : "a".push 'b' = "ac" := by unchecked (Eq.refl ("a".push 'b'))
theorem probe_str_ofList : String.ofList ['a', 'b'] = "ab" := by unchecked (Eq.refl (String.ofList ['a', 'b']))
theorem probe_str_toList : "ab".toList = ['a', 'b'] := by unchecked (Eq.refl ("ab".toList))
theorem probe_str_decide_eq_true : decide ("abc" = "abc") = true := by decide
theorem probe_str_decide_eq_false : decide ("abc" = "abd") = false := by decide
theorem probe_str_decide_length : decide ("αβ".length = 2) = true := by decide
theorem probe_str_decide_utf8 : decide ("😀".utf8ByteSize = 4) = true := by decide
